import Q484.HeightFull.Rank61SingleAway
import Q484.JointCrystal.ManyNodeSampleReceive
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

open Q484.HeightGrid Q484.Height
theorem rank61SingleReceive {D : T → Type} {n m : ℕ}
    (e : Fin n ≃ SingleCol I J) (t : Fin (m^2) ↪ ZMod N × ZMod N)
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
    let b₀ : FinitePlace F → ℝ := receivingCost p B
    let coord := fun y => ratio (point (ok y) (a y))
    (∀ v, 0 ≤ b₀ v) ∧ (∀ s, coefficientCost s b₀ (fun _ => 0) ≤ B) ∧
    ∀ (v : ↥recv) (x : Fin n → ZMod N),
      ((univ.map (rank61SingleSample e t)).filter fun y =>
        ¬ ∀ i, v.val (coord ((x+y) ∘ e.symm ∘ collapseCol ∘ idx) i) ≤ Real.exp (b₀ v.val)).card ≤
        Fintype.card Blk*C := by
  intro recv b₀ coord
  obtain ⟨_,pos,cost,bound⟩ := manyNodeSampleReceive idx p place σ hs ok a π bad hb hbad hq hx ht
  refine ⟨pos,cost,?_⟩
  intro v x
  have card (r : ZMod N) : ∑ i, (bad v i r).card ≤ Fintype.card Blk*C := by
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s:=univ) fun i _ => hbad v i r)
  let except := univ.filter fun y : Fin n → ZMod N =>
    ¬ ∀ i, v.val (coord (y ∘ e.symm ∘ collapseCol ∘ idx) i) ≤ Real.exp (b₀ v.val)
  have cut := rank61SingleSampleFees e t (fun _ : Unit => rank61SingleBadFold (bad v))
    (fun _ r => (rank61SingleBadFold_card (bad v) r).trans (card r)) (fun _ => except)
    (fun _ y hy h => (mem_filter.mp h).2 (bound v _ (rank61SingleBadFold_keep e idx (bad v) y hy))) () x
  refine le_trans (card_le_card ?_) cut
  intro y hy
  obtain ⟨hu,hn⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hu,mem_filter.mpr ⟨mem_univ _,hn⟩⟩

#print axioms rank61SingleReceive
end Q484.JointCrystal