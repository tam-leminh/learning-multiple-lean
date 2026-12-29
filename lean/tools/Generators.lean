module

public import UniformFour
public import UniformFive
public import UniformRateCode
public meta import UniformRateCode
public meta import UniformFour
public meta import UniformFive
public meta import UniformCandidateProgram
public meta import UniformPacketRaw
public meta import UniformPacketProgram
public meta import UniformOrders
public meta import UniformEnumeration
public meta import UniformRawProgram
public meta import UniformTrialRow
public meta import UniformProbe
public meta import UniformProbeBudget
public meta import UniformDecision
public meta import UniformThreshold
public meta import UniformHorizon
public meta import NetEvalExpr

/-! Small executable checks on the actual generators. All inputs to these
builders are integers or flags. Exact real evaluation is separate. -/

set_option autoImplicit false
set_option warningAsError true

open GraphClustering

private def replicated := UniformFour.generate 1 2 2 1 1 1 (d := 2) (by decide) (fun _ => false)
private def single := UniformFive.generate 1 2 1 1 1 (d := 2) (by decide)

-- Two vertices, one feature. Every candidate is considered at three levels.
#guard replicated.lists.rows.length == 150
#guard (Uniform.trials 1 2).length == 450
#guard (UniformPacket.generate 2 0 1 2).scores.length == 16
#guard (Uniform.Score.generate 1 1 0).isEmpty
#guard (Uniform.indices 2 1).length == 324

-- Four posterior bits per vertex and four coloring bits per graph.
#guard UniformRaw.seedSize 2 1 1 == 12
#guard UniformPacketRaw.seedSize 2 2 1 1 == 24
#guard UniformFive.draws 1 2 1 1 1 == 12 + 2 + 450

-- Variable known rates. The exponent is 2^3 and the full base expression
-- is built from the two rate inputs, with its integer and power charges.
#guard ((UniformWalk.Rate.generate 2 2 3 1 1).rate 0).ops == 177
#guard ((UniformWalk.Rate.generate 2 2 3 1 1).rate 1).ops == 177

-- Include the empty probe and a block wider than the two available steps.
#guard (UniformProbe.program 0 0).work 0 0 == 1
#guard ((single.row.decision 0).probe.work 2 3) ≤ UniformProbe.budget 2 1
#guard (Uniform.Threshold.generate 4).work ≤ 256 * (4+1)^2
#guard (Uniform.Horizon.program 32).ops ≤ 64 * (32+1)^2
