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
modules += 'TwoCost TwoPost TwoArithmetic TwoSelection TwoCover TwoFinite TwoThresholds'.split()
targets += ['FranklPoint.'+n for n in ('two_cost','two_posterior_upper','two_point_of_cover',
       'exists_second','two_test_sound','two_point_bound','two_finite_frequency')]
targets += ['FranklPoint.two_above_'+n for n in (
    '4006 4007 4008 4009 4010 4015 4017 4018 4019 4020 4021 4022 4023 4024 4025 4030 '
    '4035 4040 40421 4043 4044 4045 4050 4060 4070 4080 4090 4100 4120 4150 4200 4250').split()]
modules += ('Perturb PerturbWinner Output OutputCover Clipping '
            'ClipScalar ClipFinite ClipThresholds ClipRate').split()
targets += ['FranklPoint.'+n for n in ('perturb_entropy','perturb_event','perturb_winner',
         'posterior_output','output_of_cover','clip_event','clip_cost','clip_combine',
         'clip_test_sound','clip_bound','clip_finite_frequency','frequency_rate')]
targets += ['FranklPoint.clip_above_'+n for n in (
    '4009 4010 4015 4020 4025 4030 4035 4040 40421 40425 4043 4045 40475 4050 '
    '40525 4055 40575 4060 40625 4065 40675 4070 4075 4080 4085 4090 4095 4100').split()]
modules += 'Thin Balance DeleteBound DeleteTests DeleteFrequency DeleteThresholds'.split()
targets += ['FranklPoint.'+n for n in ('thin_loss','thin_lower','clip_general','thin_winner',
         'delete_bound','delete_test_sound','delete_frequency','deletion_test_frequency')]
targets += ['FranklPoint.delete_above_'+n for n in (
    '4009 4010 4015 4020 4025 4030 4035 4040 40421 40425 4043 4045 40475 4050 '
    '40525 4055 40575 4060 40625 4065 40675 4070 40725 4075 40775 4080 40825 4085 '
    '40875 4090 40925 4095').split()]
modules += ('Maximum Hellinger Reflection OptimalBound RationalLoss Contraction '
            'ActiveMargin MarginBound MarginTests MarginLarge MarginSmall MarginRate').split()
targets += ['FranklPoint.'+n for n in (
    'Optimum.active Optimum.active_ratio Optimum.clip_active clip_loss '
    'clip_reflect clip_thin exists_optimum hellinger_sum '
    'margin_bound margin_frequency margin_rate optimal_bound '
    'output_entropy rational_loss uniform_of_entropy variance_bound').split()]
targets += ['FranklPoint.margin_above_'+n for n in (
    '4006 4007 4008 4009 4010 4015 4020 4025 4030 4035 4040 40421 40425 4045 '
    '4050 4055 4060 4065 4070 4075 4080 4085 4090 4095 4100 4105 4110 4115 '
    '4120 4125 4130 4135 4140 4145 4150 4155 4160 4165 4170 4175 4180 4185 '
    '4190 4195 4200 4210 4220 4230 4240 4250 4260 4270 4280 4290 4300 4310 '
    '4320 4330 4340 4350 4360 4370 4380 4390 4400 4450 4500').split()]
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
