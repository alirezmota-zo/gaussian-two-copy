import LeanChecker
open Lean

#eval do
  for m in ["Links", "MaxDefs", "LocalPos", "Attainment", "Stationary", "Existence", "Comparison", "Marginals", "Rigidity", "Charge", "ChargeGraph", "Rotation", "CutTransform", "Loops", "LoopSignal", "FairMarks", "Extremes", "FourGap", "Counterexample", "ShiftCycle", "CycleFactor", "RingEntropy", "SignedAttainment", "SignedStationary", "SignedDistance", "SignedFiberSelection", "SignedAffineMetric", "SignedRotation", "SignedGauge", "SignedGaugeCount", "FixedGaugeCard", "FourSiteHarmonic", "FourSiteInverseMinor"] do
    IO.println s!"Replaying {m}"
    replayFromImports m.toName
  IO.println "All 33 modules passed LeanChecker.replayFromImports."
