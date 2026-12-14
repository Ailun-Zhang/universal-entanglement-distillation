#!/usr/bin/env python3
"""Optional vector plot from the numerical outputs of herald_alignment.py.
Requires Matplotlib. Uses no raw files and makes no network requests.
"""
from pathlib import Path
import argparse
import csv
import os
import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D

NAVY="#152c3a"
BLUE="#096791"
RED="#bc4c23"
GREY="#72848f"
DATE=[("2016-04-15","April 2016",BLUE,"o"),("2016-06-14","June 2016",RED,"^")]


def read_csv(directory, name):
    with (directory/name).open(encoding="utf-8",newline="") as stream:
        return list(csv.DictReader(stream))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--input",type=Path,default=Path("results"))
    ap.add_argument("--output",type=Path,default=Path("figures"))
    args=ap.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    rows=read_csv(args.input,"alignment.csv")
    pairs=read_csv(args.input,"temporal_products.csv")
    mpl.rcParams.update({
        "font.size":9.2,"font.family":"DejaVu Sans","axes.edgecolor":GREY,
        "axes.spines.top":False,"axes.spines.right":False,
        "axes.labelcolor":NAVY,"xtick.color":NAVY,"ytick.color":NAVY,
        "xtick.labelsize":8.4,"ytick.labelsize":8.4,"text.color":NAVY,
        "mathtext.fontset":"dejavusans","pdf.fonttype":42,"ps.fonttype":42,
        "svg.hashsalt":"munich-herald-control","axes.linewidth":0.7,
        "xtick.major.width":0.7,"ytick.major.width":0.7,
        "xtick.major.size":3,"ytick.major.size":3,
    })
    fig,(a,b)=plt.subplots(1,2,figsize=(7.35,2.89))
    fig.subplots_adjust(left=.087,right=.99,bottom=.191,top=.775,wspace=.275)
    a.set_title("(a)  Shift only the herald",loc="left",pad=7,fontsize=9.5,weight="bold")
    b.set_title("(b)  Keep each herald aligned",loc="left",pad=7,fontsize=9.5,weight="bold")
    a.axvspan(-.55,.55,color="#dcecf5",lw=0,zorder=0)
    a.axhline(2,color=GREY,lw=.85,ls=(0,(3,2.1)),zorder=1)
    a.text(13.95,2.04,"Local mean bound",ha="right",va="bottom",color="#5d6d77",fontsize=7.9)
    a.set(xlim=(-.65,14.6),ylim=(.87,2.36),xlabel="Herald offset (accepted events)",
          ylabel="Game score",xticks=[0,1,2,4,6,8,10,12,14],yticks=[1,1.25,1.5,1.75,2,2.25])
    b.set(xlim=(.4,14.6),ylim=(-2.6,2.6),xlabel="Lag (accepted events)",
          ylabel="Product residual (SD)",xticks=[1,2,4,6,8,10,12,14],yticks=[-2,-1,0,1,2])
    b.axhspan(-1,1,color="#edf1f3",lw=0,zorder=0)
    b.axhline(0,color=GREY,lw=.75,zorder=1)
    for j,(run,name,col,sym) in enumerate(DATE):
        d=[r for r in rows if r["run"]==run]
        k=[r for r in pairs if r["run"]==run]
        shift=(-.12,.12)[j]
        spec={"s":21 if sym=="o" else 25,"marker":sym,
              "color":col,"edgecolors":"white","linewidths":.4,"zorder":3}
        a.scatter([int(r["offset_events"])+shift for r in d],
                  [float(r["game_S"]) for r in d],**spec)
        b.scatter([int(r["lag_events"])+shift for r in k],
                  [float(r["difference"])/float(r["conditional_order_sd"]) for r in k],**spec)
    legends=[Line2D([],[],linestyle="none",marker=sym,color=col,markersize=5.2,
                    markeredgecolor="white",markeredgewidth=.4,label=name)
             for run,name,col,sym in DATE]
    fig.legend(handles=legends,loc="upper center",bbox_to_anchor=(.53,1.005),ncol=2,
               frameon=False,handlelength=.85,columnspacing=1.8,fontsize=8.8)
    for ext,meta in (("pdf",{"CreationDate":None,"ModDate":None}),("png",{}),("svg",{"Date":None})):
        fig.savefig(args.output/("alignment."+ext),dpi=320,metadata=meta)
    plt.close(fig)


if __name__=="__main__":
    main()
