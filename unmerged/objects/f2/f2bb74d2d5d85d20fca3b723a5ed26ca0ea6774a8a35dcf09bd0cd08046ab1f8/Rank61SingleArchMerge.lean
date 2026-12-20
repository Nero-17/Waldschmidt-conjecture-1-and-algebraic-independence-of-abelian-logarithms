import Q484.HeightFull.Rank61SingleArch
import Q484.JointCrystal.ManyNodeMarkedRow
import Q484.JointCrystal.ManyNodeDoubleRatio
import Q484.SingleCrystal.ChainSampleArchJoint
import Q484.SingleCrystal.ChainSampleArchScale
open NumberField Finset
open scoped NumberField Classical
namespace Q484.HeightGrid
open Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.Local Q484.Crystal Q484.Upper Q484.AddChange
open WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
theorem rank61SingleArchMerge {I E A₀ A₁ F K : Type} {J : I → Type} [LinearOrder I] [Fintype I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    {d d₀ p : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (e : Fin d₀ ≃ SingleCol I (PairIndex I)) (idx : Fin d ≃ Col I (PairIndex I)) (t₀ : Fin (p^2) ↪ ZMod N × ZMod N)
(W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels J i → F)

    (π : I → E →+ A₁) (he : ∀ z i, base z i = π i z)
    (proj : ∀ (z : killedBy N E) (i : I), π i z.val = (β₁.symm ((basis z).1 i)).val)
    {C : ℕ}
    (marked : InfinitePlace F → I → A₁ → Prop)
    (moving : InfinitePlace F → Fin 2 → A₁ → Prop)
    (fixed : InfinitePlace F → Fin 2 → A₀ → Prop)
    (hm : ∀ w i (x : A₁) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ C ∧ ∀ a ∉ bad, marked w i (x + (β₁.symm (e a)).val))
    (hu : ∀ w j (x : A₁) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ C ∧ ∀ a ∉ bad, moving w j (x + (β₁.symm (e a)).val))
    (hf : ∀ w j (x : A₀) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ C ∧ ∀ a ∉ bad, fixed w j (x + (β₀.symm (e a)).val))
    (C₁ C₀ : ℝ)
    (h : ∀ (w : InfinitePlace F) (r : ZMod N) z (a : Fin 2 → A₀) (b : Fin 2 → A₁),
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • b j = 0) →
      (∀ i, marked w i (base z i)) → (∀ j, moving w j (b j)) → (∀ j, fixed w j (a j)) →
      let ok := manyNodeDoubleGood base mark r z a b
      let u := gridPhysical (J:=Labels J) (L:=F) W₁ r.val N (fun i => φ₁ (combined (base z) (fun _ => b) i))
        (fun i j => φ₁ (marks mark i j)) (manyNodeMarkedVector (vec r z a b)) (tor r z a b)
      let v := gridPhysical (J:=NoLabels) (L:=F) W₀ r.val N (fun i => φ₀ (a i))
        (fun _ j => Empty.elim j) (fun i => vec r z a b (.inr (false,i))) (fun _ j => Empty.elim j)
      (∀ i, ‖w.embedding (ratio (point ok u) i)‖ ≤ Real.exp (C₁*(1+Real.log N))) ∧
      (∀ i, ‖w.embedding (ratio (point ok v) i)‖ ≤ Real.exp (C₀*(1+Real.log N)))) :
    let keep := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (N:=N) (A₀:=A₀) base mark)
    let values := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (K:=K) (F:=F) (N:=N) (J:=J) W₀ W₁ base mark φ₀ φ₁ vec tor)
    ∃ arch : InfinitePlace F → (Fin d → ZMod N) → Prop,
      (∀ w (x : Fin d₀ → ZMod N), ((univ.map (rank61SingleSample e t₀)).filter fun y =>
        ¬ arch w ((x+y) ∘ e.symm ∘ collapseCol ∘ idx)).card ≤ Fintype.card (CurveBoxBlock I) * C) ∧
      ∀ w y, arch w y → ∀ i,
        ‖w.embedding (ratio (point (keep y) (values y)) i)‖ ≤ Real.exp (max C₁ C₀*(1+Real.log N)) := by
  intro keep values
  choose arch hw bound using fun w => rank61SingleArch P₀ Q hQ e idx t₀ basis β₀ β₁ π proj
    (marked w) (moving w) (fixed w) (hm w) (hu w) (hf w)
  refine ⟨arch,hw,?_⟩
  intro τ y hy i
  let z := curveModelDecode N P₀ Q hQ basis β₀ β₁ (y ∘ idx.symm)
  obtain ⟨hz,hmarked,hmoving,hfixed⟩ := bound τ y hy
  obtain ⟨left,right⟩ := h τ _ _ _ _ hz (fun j => (z.2.1 j).property) (fun j => (z.2.2 j).property)
    (fun i => by rw [he]; exact hmarked i) hmoving hfixed
  let a := fun j => (z.2.1 j).val
  let b := fun j => (z.2.2 j).val
  let w := curveModelMarked N P₀ z.1
  let r := y (idx.symm .scalar)
  let u := gridPhysical (J:=Labels J) (L:=F) W₁ r.val N (fun i => φ₁ (combined (base w) (fun _ => b) i))
    (fun i j => φ₁ (marks mark i j)) (vec r w a b) (tor r w a b)
  let v := gridPhysical (J:=NoLabels) (L:=F) W₀ r.val N (fun i => φ₀ (a i))
    (fun _ j => Empty.elim j) (fun i => vec r w a b (.inr (false,i))) (fun _ j => Empty.elim j)
  have hn := Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast NeZero.pos N)
  have hl : 0 ≤ 1+Real.log N := by positivity
  obtain ⟨j,hj⟩ := doubleGridJoin_ratio (J:=J) {u with B := manyNodeMarkedVector u.B} v
    (keep y) (keep y) (keep y) (by simp) i
  rw [manyNodeMarkedVector_join] at hj
  change ‖τ.embedding (ratio (point (keep y) (doubleGridJoin u v)) i)‖ ≤ _
  rw [← hj]
  cases j with
  | inl k => exact (left k).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hl))
  | inr k => exact (right k).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hl))
#print axioms rank61SingleArchMerge
end Q484.HeightGrid

