import Q484.JointCrystal.ManyNodeSampleBad
import Q484.Local.DiscReceivingRate
import Q484.HeightFull.MarkedProjection
namespace Q484.JointCrystal
open Q484.Local Q484.Division Q484.Crystal Q484.Height.MarkedProjection NumberField Finset IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {I J T F K L : Type} [Fintype I] [DecidableEq I] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] [NormedField L] [Algebra K L]
    {d N : ℕ} [NeZero N] (idx : Fin d ≃ Col I J)
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Blk" => CurveBoxBlock I
local notation "Grid" => (Fin d → ZMod N)

def manyNodeLocalTriple {D : T → Type} (σ : F →ₐ[K] L) (a : Values (F:=F) D)
    (B : ℝ) (i : T) : Prop :=
  ‖σ (a.B i)‖ ≤ Real.exp B ∧ ‖σ (a.W i)‖ ≤ Real.exp B ∧ ‖σ (a.W' i)‖ ≤ Real.exp B ∧
    ∀ j, ‖σ ((a.W i - a.U i j)⁻¹)‖ ≤ Real.exp B ∧ ‖σ (a.Y i j)‖ ≤ Real.exp B ∧
      ‖σ ((a.Y i j)⁻¹)‖ ≤ Real.exp B

theorem manyNodeRatioBound {D : T → Type} (σ : F →ₐ[K] L) (ok : Prop)
    (a : Values (F:=F) D) {B : ℝ} (hb : 0 ≤ B)
    (hx : ok → ‖σ a.X‖ ≤ Real.exp B) (ht : ok → ∀ i, manyNodeLocalTriple σ a B i)
    (j : Unit × P D) : ‖σ (ratio (point ok a) j)‖ ≤ Real.exp B := by
  by_cases ho : ok
  · rcases j with ⟨_,_|(_|⟨i,l⟩|⟨⟨i,j⟩,l⟩)⟩
    · simpa [ratio,point,denom,ho] using Real.one_le_exp_iff.mpr hb
    · simpa [ratio,point,denom,ho,coord] using hx ho
    · obtain ⟨h₁,h₂,h₃,_⟩ := ht ho i
      fin_cases l <;> simp [ratio,point,denom,ho,coord] at * <;> assumption
    · obtain ⟨h₁,h₂,h₃⟩ := (ht ho i).2.2.2 j
      fin_cases l <;> simp [ratio,point,denom,ho,coord] at * <;> assumption
  · simp [ratio,point,denom,ho,(Real.exp_pos B).le]

theorem manyNodeSampleReceive {D : T → Type}
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (ok : Grid → Prop) (a : Grid → Values (F:=F) D)
    (π : T → Blk) (bad : ↥(receivingPlaces F place) → Blk → ZMod N → Finset Vec)
    {C q : ℕ} {B : ℝ} (hb : 0 ≤ B) (hbad : ∀ v b r, (bad v b r).card ≤ C)
    (hq : Fintype.card Blk*C*q ≤ N^2)
    (hx : ∀ v y, ok y → ‖σ v (a y).X‖ ≤ Real.exp B)
    (ht : ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
      manyNodeLocalTriple (σ ((receivingIndex F place).symm v)) (a y) B i) :
    let recv := receivingPlaces F place
    let accept := fun (v : ↥recv) y => curveBoxChartKeep idx (bad v) y
    let b₀ : FinitePlace F → ℝ := receivingCost p B
    (∀ v y, (univ.filter fun z => ¬accept v (y + curveSampleEmbed idx z)).card * q ≤
      Fintype.card (Blk → Vec)) ∧ (∀ v, 0 ≤ b₀ v) ∧
    (∀ s, coefficientCost s b₀ (fun _ => 0) ≤ B) ∧
    ∀ (v : ↥recv) y, accept v y → ∀ j, v.val (ratio (point (ok y) (a y)) j) ≤ Real.exp (b₀ v.val) := by
  intro recv accept b₀
  refine ⟨fun v y => curveTranslatedBad idx (bad v) (hbad v) hq y,receivingCost_nonneg p hb,?_,?_⟩
  · intro s
    simpa [coefficientCost,b₀] using receivingCost_sum (F:=F) p hb s
  · intro v y hy j
    exact receivingCost_exp p place σ hs v _ B (manyNodeRatioBound _ _ _ hb
      (hx _ y) (fun ho i => ht v y ho i (hy (π i))) j)

#print axioms manyNodeRatioBound
#print axioms manyNodeSampleReceive
end Q484.JointCrystal
