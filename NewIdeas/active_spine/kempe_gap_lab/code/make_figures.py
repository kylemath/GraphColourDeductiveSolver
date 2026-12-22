# Figures for LAB_LOG.md. Numbers come from data/*.txt (see each caption in the log).
import os,matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
O=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','figures'); B,R,G,I='#257de0','#f47230','#666666','#191919'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':11,'text.color':I,'axes.labelcolor':I,'xtick.color':G,'ytick.color':G,'axes.edgecolor':'#cccccc','axes.spines.top':False,'axes.spines.right':False,'axes.titleweight':'bold','axes.titlesize':12,'axes.titlelocation':'left'})
def save(f,n): f.tight_layout(); f.savefig(os.path.join(O,n),dpi=160,facecolor='white'); plt.close(f)
f,a=plt.subplots(figsize=(7,3.8)); y=[1,.5,.25,.125,.0625]; b=a.bar(range(3,8),y,width=.5,color=B)
for x,v,t in zip(range(3,8),y,['1','1/2','1/4','1/8','1/16']): a.text(x,v+.02,t,ha='center')
a.set(title='Lowest share of good colourings halves with each degree',xlabel='degree of the removed vertex',ylabel='lowest good share found',ylim=(0,1.12)); save(f,'fig1_halving_law.png')
f,ax=plt.subplots(1,2,figsize=(9,3.8))
for a,x,v,t,yl in ((ax[0],[5,6,7,8],[1,3,6,29],'Which colourings: new obstructions','independent new types'),(ax[1],[5,6,7],[1,8,187],'How many colourings: laws needed','law types')):
    a.bar(x,v,width=.5,color=B); a.set_xticks(x); a.set(title=t,xlabel='boundary length',ylabel=yl,ylim=(0,max(v)*1.12))
    for p,q in zip(x,v): a.text(p,q+max(v)*.02,str(q),ha='center')
save(f,'fig2_growth.png')
f,a=plt.subplots(figsize=(7.6,4)); n=['20 vertices*','26 vertices*','32 vertices*','G67','G81','G87']; v=[.3384,.3020,.3060,.4025,.4077,.4378]
a.barh(n[::-1],v[::-1],height=.5,color=B)
for i,q in enumerate(v[::-1]): a.text(q+.006,i,f'{q:.3f}',va='center')
a.axvline(.25,color=R,lw=2); a.text(.244,5.55,'conjectured floor 1/4',ha='right',color=I); a.set(title='Good share stays above the floor; a counterexample needs 0',xlabel='lowest good share at any degree-5 vertex   (* worst internally 6-connected graph found by search)',xlim=(0,.5),ylim=(-.5,5.9)); a.xaxis.label.set_size(9); save(f,'fig3_slack.png')
