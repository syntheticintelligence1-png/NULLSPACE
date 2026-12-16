"""Additional three-leaf experiment, same acquisition and gates."""
from run import evaluate,summarize,BASE
import csv,json
def run(hz=350000):
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    rows=[]
    with (BASE/f'three_{hz}.csv').open('w',newline='') as fh:
        for n,h,count in [(64,1,8),(128,2,8),(256,4,1)]:
            for variant in range(count):
                for mask in range(8):
                    row=evaluate(n,h,hz,'facial',mask,variant,3)
                    if not rows:csv.DictWriter(fh,fieldnames=row).writeheader()
                    csv.DictWriter(fh,fieldnames=row).writerow(row)
                    rows.append(row)
    report=summarize(rows)
    print(json.dumps(report,indent=2))
    (BASE/f'three_{hz}.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':run()
