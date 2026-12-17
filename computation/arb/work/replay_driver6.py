"""Read-only replay from work/ and out/, all subprocesses in optimized isolated arithmetic."""
import subprocess,sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
here=Path(__file__).resolve().parent
jobs={}
for tag,c,C,k,t,extra in [
    ('low',2,4,129,'2.83',()),('mid',4,'5.5',129,'2.24',()),('six','5.5',6,129,2,()),
    ('sixhalf',6,'6.5',142,2,()),('seven','6.5',7,197,2,()),('sevenhalf',7,'7.5',276,2,()),
    ('eight','7.5',8,389,2,()),('nine',8,9,788,2,()),('ten',9,10,1636,2,()),
    ('forward',6,7,129,2,(0,))]:
    jobs['prism-'+tag]=('contour_cover6',c,C,k,t,*extra)
for tag,entry,args in [
    ('count-low','counting',('low',)),
    ('count-high','counting',('high',)),('count-five','fivecount',()),('count-four','variance',()),
    ('count-extension','variance',('extend',)),('count-infinite','infinite_count',()),
    ('endpoint','endpoint',()),('sparse','sparse',()),('density','density',()),('density-tail','density_tail',()),
    ('zone-radial','zone',('radial',)),('zone-six','zone',(6,7,215,'reverse')),
    ('zone-seven','zone',(7,8,500)),('zone-nine','zone',(8,10,2800)),('zone-high','zone',(10,22,19800)),
    ('low-3-23','lowrank',(3,23)),('low-24-45','lowrank',(24,45)),('low-46-64','lowrank',(46,64))]:
    jobs[tag]=(entry+'6',*args)

def run(tag):
    cmd,*args=jobs[tag]
    return subprocess.check_output([sys.executable,'-E','-B','-O',str(here/(cmd+'.py')),*map(str,args)],cwd=here,timeout=1150)

def replay(tag):
    inventory=dict(line.split() for line in (here/'data6'/'inputs6.sha256').read_text().splitlines())
    names=[tag+'-'+v+'.txt' for v in ('5','6') if tag+'-'+v+'.txt' in inventory]
    if len(names)!=1 or run(tag)!=(here.parent/'out'/names[0]).read_bytes():raise ValueError(tag)
    return 'matched '+names[0]
if __name__=='__main__':
    with ThreadPoolExecutor(max_workers=3) as pool:
        for msg in pool.map(replay,jobs):print(msg,flush=True)
    jobs['join']=('join6',)
    if run('join')!=(here.parent/'out'/'join-6.txt').read_bytes():raise ValueError('join')
    print('matched join-6.txt')
