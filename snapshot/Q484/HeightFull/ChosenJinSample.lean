import Q484.SingleCrystal.ChainShiftJetGeometry
import Q484.SingleCrystal.ChainJointSelection
namespace Q484.MovingCompare
open Q484.PositiveSection Q484.AddChange Q484.Local Q484.Smooth NumberField Finset
open scoped NumberField Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem chosenJinSample {F I V : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I]
    {c : ℕ} {R A B H : ℝ} {x : I → V → F} (geo : ChainShiftJetGeometry c R A B H x) :
    ∃ (sample : Finset I) (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
      (b : FinitePlace F → ℝ),
      sample.Nonempty ∧ sample.card = ⌈R^31⌉₊^2 ∧
      (∀ l (i : I), (sample.filter fun y => i+y ∈ bad l).card ≤ c) ∧
      (∀ l (i : I), (sample.filter fun y => i+y ∈ bad' l).card ≤ c) ∧
      (∀ v, 0 ≤ b v) ∧ (∀ s, coefficientCost s b (fun _ => 0) ≤ B) ∧
      (∀ v i, i ∉ bad v → ∀ j, v (x i j) ≤ Real.exp (b v)) ∧
      (∀ v i, i ∉ bad' v → ∀ j, ‖v.embedding (x i j)‖ ≤ Real.exp A) := by
  letI := geo.fj
  letI := geo.dj
  letI := geo.ga
  letI := geo.fa
  letI := geo.da
  letI := geo.fp
  letI := geo.np
  letI := geo.dp
  obtain ⟨f,sample,hfi,hinj,_,hs,hcard,hf,ha⟩ := curveJointSelection geo.hN geo.hg geo.hA
    geo.embed geo.loci geo.hbad geo.recv c geo.q geo.hq geo.hc geo.hcg geo.hi geo.hp geo.ht
    geo.accept geo.arch geo.good geo.ha geo.hw
    (fun f h inj => (geo.other f h inj).1) (fun f h inj => (geo.other f h inj).2)
  obtain ⟨b,hb,cost,reg⟩ := geo.finBound f hfi hinj
  refine ⟨sample,(fun v => univ.filter fun i => ¬geo.good f v i),
    (fun v => univ.filter fun i => ¬geo.arch v i),b,hs,hcard.trans geo.hsz,?_,?_,hb,cost,?_,?_⟩
  · intro v i
    simpa only [mem_filter,mem_univ,true_and] using hf v i
  · intro v i
    simpa only [mem_filter,mem_univ,true_and] using ha v i
  · intro v i hi
    exact reg v i (by simpa using hi)
  · intro v i hi
    exact geo.archBound v i (by simpa using hi)
#print axioms chosenJinSample
end Q484.MovingCompare
