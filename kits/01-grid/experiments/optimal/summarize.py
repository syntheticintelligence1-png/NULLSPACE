import json,csv
from pathlib import Path
with open('benchmarks.csv','w',newline='') as f:
 w=csv.writer(f)
 w.writerow(['n','faults','guide_3_uohm','optimal_3_uohm','optimal_4_uohm','pairs_3','pairs_4'])
 for n in range(3,21):
  p=Path(f'n{n}/results.json')
  if not p.exists():continue
  obj=json.loads(p.read_text())
  a,b,c=[obj['reference_3']]+[obj[f'optimal_{k}']['best'] for k in [3,4]]
  w.writerow([n,2*n*(n-1),*[row['half_gap_microohm'] for row in [a,b,c]],b['pairs'],c['pairs']])
