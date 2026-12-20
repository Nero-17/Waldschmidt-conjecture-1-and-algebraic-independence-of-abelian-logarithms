import Q484.HeightFull.Rank61SingleThin
import Q484.HeightFull.Rank61SingleRawMasks
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Local Q484.JointCrystal Q484.Division
open Q484.Height.MarkedProjection NumberField IsDedekindDomain Finset
open scoped NumberField Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem rank61SingleRawSample {I J F K V T : Type} [Fintype I] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] {N d D m : ℕ} [NeZero N]
    (idx : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (t : Fin (N^2) ↪ ZMod N × ZMod N) (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {L : T → Type} (ok : (Fin D → ZMod N) → Prop)
    (vals : (Fin D → ZMod N) → Values (F:=F) L)
    (raw : (Fin D → ZMod N) → V → F)
    (sub : ∀ y, ok y → ∀ j, ∃ k, ratio (point (ok y) (vals y)) k = raw y j)
    (b : FinitePlace F → ℝ) (U A : ℝ) (c₀ c₁ c₂ c q : ℕ) [NeZero m]
    (hq : 0 < q) (hc : c ≤ m^2) (hc₀ : 1 ≤ c)
    (hp : 3 * (m^2*m^2) < N^2)
    (ht : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (Fin d → ZMod N)) * (m^2).choose c) < q^c)
    (hr₀ : c₀*q ≤ N^2) (hf₁ : c₁ ≤ c) (ha₂ : c₂*q ≤ N^2) :
    let recv := receivingPlaces F place
    let coord := fun y => ratio (point (ok y) (vals y))
    let lift := fun x : Fin d → ZMod N => x ∘ e.symm ∘ collapseCol ∘ idx
    let sample := univ.map (rank61SingleSample e t)
    let pt := fun y => if ok (lift y) then raw (lift y) else 0
    (∀ (v : ↥recv) x, (sample.filter fun y =>
      ¬ ∀ i, v.val (coord (lift (x+y)) i) ≤ Real.exp (receivingCost p U v.val)).card ≤ c₀) →
    (∀ v ∉ recv, ∀ x, (sample.filter fun y =>
      ¬ ∀ i, v (coord (lift (x+y)) i) ≤ Real.exp (b v)).card ≤ c₁) →
    (∃ arch : InfinitePlace F → (Fin D → ZMod N) → Prop,
      (∀ w x, (sample.filter fun y => ¬ arch w (lift (x+y))).card ≤ c₂) ∧
      ∀ w y, arch w y → ∀ i, ‖w.embedding (coord y i)‖ ≤ Real.exp A) →
    ∃ (S : Finset (Fin d → ZMod N)) (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N)),
      S ⊆ sample ∧ S.card = m^2 ∧ (∀ v x, (S.filter fun y => x+y ∈ bad v).card ≤ c) ∧
      (∀ v x, (S.filter fun y => x+y ∈ bad' v).card ≤ c) ∧
      (∀ (v : ↥recv) y, y ∉ bad v.val → ∀ j,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v)) (pt y j)‖ ≤ Real.exp U) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → ∀ j, v (pt y j) ≤ Real.exp (b v)) ∧
      (∀ (w : InfinitePlace F) y, y ∉ bad' w → ∀ j, ‖w.embedding (pt y j)‖ ≤ Real.exp A) := by
  intro recv coord lift sample pt hr hf ha
  obtain ⟨bad,bad',hb,hb',rest⟩ := rank61SingleRawMasks idx e t p place ok vals raw sub b U A c₀ c₁ c₂ hr hf ha
  have size : sample.card = N^2 := by simp only [sample,card_map,card_univ,Fintype.card_fin]
  obtain ⟨S,hsub,hsize,hfin,hinf⟩ := rank61SingleThin (N:=N) (t:=m^2) sample size recv bad bad'
    c q hq hc hc₀ hp ht (by
      intro l hl x
      have bound := hb l x
      rw [if_pos hl] at bound
      exact (Nat.mul_le_mul_right _ bound).trans hr₀)
    (fun w x => (Nat.mul_le_mul_right _ (hb' w x)).trans ha₂)
    (by
      intro l hl x
      have bound := hb l x
      rw [if_neg hl] at bound
      exact bound.trans hf₁)
  exact ⟨S,bad,bad',hsub,hsize,hfin,hinf,rest⟩

#print axioms rank61SingleRawSample
end Q484.Signed.Direct