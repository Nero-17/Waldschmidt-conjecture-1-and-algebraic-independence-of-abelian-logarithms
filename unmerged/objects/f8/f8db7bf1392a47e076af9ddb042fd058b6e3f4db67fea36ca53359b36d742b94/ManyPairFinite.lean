import Q484.JointCrystal.ManyPairFiniteRow
import Q484.JointCrystal.ManyNodeSamplePrice
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal WeierstrassCurve.Affine Real
variable {K : Type} [Field K] [NumberField K]

open Q484.Scales Filter Finset

private theorem pairRatioFinite {I F : Type} [Field F] [NumberField F] (ok : Prop)
    (a : Values (F:=F) (fun _ : I => Empty)) (v : FinitePlace F) {B : ℝ} (hb : 0 ≤ B)
    (hx : a.X = 0)
    (ht : ok → ∀ i, v (a.B i) ≤ exp B ∧ v (a.W i) ≤ exp B ∧ v (a.W' i) ≤ exp B)
    (j : Unit × P (fun _ : I => Empty)) : v (ratio (point ok a) j) ≤ exp B := by
  by_cases ho : ok
  · rcases j with ⟨_,_|(_|⟨i,l⟩|⟨⟨i,j⟩,l⟩)⟩
    · simpa [MarkedProjection.ratio,point,denom,ho] using Real.one_le_exp_iff.mpr hb
    · simp [MarkedProjection.ratio,point,denom,ho,coord,hx,(exp_pos B).le]
    · obtain ⟨h₁,h₂,h₃⟩ := ht ho i
      fin_cases l <;> simp [MarkedProjection.ratio,point,denom,ho,coord] <;> assumption
    · exact Empty.elim j
  · simp [MarkedProjection.ratio,point,denom,ho,(exp_pos B).le]

theorem manyPairFinite {S : Type} [Fintype S] (n : ℕ) (M : Option S → ManyNodeVectorModel K)
    (g₂ g₃ : Option S → K) :
    ∀ᶠ m : ℕ in atTop,
    let N := m^(2*n)
    let W := fun i => markedShort (g₂ i) (g₃ i)
    ∀ [NeZero N] {F G : Type} [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
      [he : ∀ i, ((W i).baseChange F).IsElliptic]
      (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
      (φ : ∀ i, (M i).A.pointsOver F →+ Point ((W i).baseChange F))
      (inj : ∀ i, Function.Injective (φ i))
      (compat : ∀ i z x y h, φ i z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
      (q : ∀ i, killedBy N ((W i).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
      (hq : ∀ i p, φ i (q i p).val = p.val)
      (P : G → ManyNodePoints W F N),
    ∃ b : FinitePlace F → ℝ, (∀ w, 0 ≤ b w) ∧
      (∀ s, coefficientCost s b (fun _ => 0) ≤ (smoothR m)^132) ∧
      ∀ (v : FinitePlace F) y j, v (ratio (point (manyPairValid P y)
        (manyPairValues P (manyPairVectorFamily M W β q P) y)) j) ≤ Real.exp (b v) := by
  choose C hC run using fun i => manyPairFiniteRow (M i) (g₂ i) (g₃ i)
  have hsum : 0 ≤ ∑ i, C i := sum_nonneg fun i _ => hC i
  filter_upwards [manyNodeSamplePrice (2*n) _ hsum] with m price
  intro N W nz F G _ _ _ _ he β φ inj compat q hq P
  choose b hb cost bound using fun i => run i F N (he:=he i)
  refine ⟨fun v => ∑ i, b i v,fun v => sum_nonneg fun i _ => hb i v,?_,?_⟩
  · intro s
    have eq (t : Finset (Option S)) : coefficientCost s (fun v => ∑ i ∈ t, b i v) (fun _ => 0) =
        ∑ i ∈ t, coefficientCost s (b i) (fun _ => 0) := by
      induction t using Finset.induction_on with
      | empty => simp [coefficientCost]
      | @insert i t hi ih => simp only [sum_insert hi, markedFiniteAdd, ih]
    rw [eq]
    refine (sum_le_sum (fun i _ => cost i s)).trans ?_
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) hsum).trans
      (price _ rfl).2
  intro v y
  apply pairRatioFinite _ _ _ (sum_nonneg fun i _ => hb i v) rfl
  intro ok a
  obtain ⟨i,j⟩ := a
  have h := bound i (β i) (φ i) (inj i) (compat i) v (q i (P y i j)) (by rw [hq]; exact ok i j)
  rw [hq] at h
  have le := exp_le_exp.mpr (single_le_sum (f:=fun i => b i v) (fun i _ => hb i v) (mem_univ i))
  exact ⟨h.1.trans le,h.2.1.trans le,h.2.2.trans le⟩

#print axioms manyPairFinite
end Q484.JointCrystal

