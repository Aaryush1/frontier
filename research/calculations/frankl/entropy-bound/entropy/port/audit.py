"""Summarize successful builds and check the printed Lean axiom dependencies."""
from pathlib import Path
import sys
import re
root=Path(__file__).resolve().parent
logs=root/'logs'
modules=('FranklEntropy RationalLogCert YangZhangLemma3 YangZhangLemma4 YangZhangCore '
         'YZSmall YZCertCheck YZBandSound YangZhangReduction YZCertificateData').split()
for k in range(1,13):
    if 4 <= k <= 6:
        modules += ['YZPairs%02dBlock'%k]
    modules += ['YZPairs%02d'%k,'YZCorners%02d'%k]
modules += ['YZCertificate4005', 'Improved', 'FrontierForm']
targets = ['Frankl4005.'+n for n in ('frequency','frequency_nat','frequency_rational','weighted_frequency')]
modules += 'Dilution PointCost PointPost PointCover PointLoss PointArithmetic PointFinite PointThresholds'.split()
targets += ['FranklPoint.'+n for n in ('point_of_cover','loss_mono','loss_antitone','test_sound',
                                       'point_bound','finite_frequency')]
targets += ['FranklPoint.above_'+n for n in (
    '4006 4007 4008 4009 4010 4015 4017 40178 4018 4019 4020 4021 4022 4023 4024 4025 '
    '4030 4035 4040 4050 4060 4070 4080 4090 4100 4120 4150 4200').split()]
if '--frequency-only' not in sys.argv:
    modules += ('MaskCost MaskPost CoverMask MaskResult TightPost TightBound TightTransport '
                'TightGrowth TightStrong TightDecimal TightThresholds TightCover DensityResult').split()
    targets += ['FranklMask.'+n for n in ('mask4005','posteriorGrowth','posterior_upper_tight',
                                         'tight4005','posteriorGrowthTight')]
    targets += ['Frankl4005.'+n for n in ('counterexample_size','half_by_columns','six_columns')]
results={}
for name in modules:
    out = (logs/(name+'.log')).read_text()
    if not (root/'build'/(name+'.olean')).is_file():
        raise ValueError(f'Missing compiled module {name}')
    if 'error:' in out or 'sorryAx' in out or 'declaration uses' in out or 'PANIC' in out:
        raise ValueError(f'Unexpected diagnostic in {name}')
    for label, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out):
        deps={ax.strip() for ax in axioms.split(',')}
        if not deps <= {'propext', 'Classical.choice', 'Quot.sound'}:
            raise ValueError(f'Unexpected dependencies {deps} in {name}')
        results[label]=axioms
for target in targets:
    print(f'{target} uses [{results[target]}]')
print(f'Checked {len(modules)} port modules and the stated dependencies of {len(targets)} results.')
