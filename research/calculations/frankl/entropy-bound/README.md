# Partial results on Frankl’s conjecture

[Proof outline, attribution, exact statements and replay](entropy/port/README.md)

The main bound for general union-closed families containing a nonempty
set is strictly greater than **801/2000**. The [bounded-size
theorems](entropy/port/PointThresholds.lean) give stronger results, including
above **0.402** through 33 billion rows and above **0.41** through 1,300
rows. The size count includes the empty set. Several density conditions
give the full **1/2** conclusion. The unrestricted conjecture is open.

The files under `entropy/bridge` give the conditional amplification
lemmas and the structural inputs are under `structure`. The certificate
in `entropy/port` discharges the required posterior inequality and
strengthens the amplification bound. See the [notice](entropy/port/NOTICE)
and [license](entropy/port/LICENSE) for third-party provenance.
