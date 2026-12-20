import Q484.SingleCrystal.ChainNodeArchPure
import Q484.SingleCrystal.ChainNodeArchRatio
import Q484.SingleCrystal.ChainSampleArchMerge
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local WeierstrassCurve.Affine NumberField Finset
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Idx" => I ⊕ (Bool × Fin 2)
attribute [local instance] modeLabelsFintype

theorem chainNodeArchPrices {K : Type} [Field K] [NumberField K]
    (g₂ g₃ : Bool → K) (u t : ∀ i, WindowLabels i → K)
    (C L H : ℝ) (hc : 0 ≤ C) (hl : 0 ≤ L) (hh : 1 ≤ H) :
    ∃ C₁ C₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₀ ∧
    ∀ {F Z A₀ A₁ : Type} [Field F] [NumberField F] [Algebra K F]
    [AddCommGroup Z] [AddCommGroup A₀] [AddCommGroup A₁]
    {N : ℕ} [NeZero N] (P₀ : Z)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A₁)
    (φ₀ : A₀ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj₁ : Function.Injective φ₁)
    (mark : ∀ i, WindowLabels i → A₁)
    (hn : ∀ i j, (2:ℕ) • φ₁ (mark i j) ≠ 0)
    (hu : ∀ i j, markedX (φ₁ (mark i j)) = algebraMap K F (u i j))
    (ht : ∀ i j, markedY (φ₁ (mark i j)) = algebraMap K F (t i j))
    (vec : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels WindowLabels i → F)
    (pole : ℕ), 1 ≤ pole →
    (∀ i : I, Fintype.card (Option (Bool × upperMarks i)) ≤ pole) →
    let R := ZMod N × Z × (Fin 2 → A₀) × (Fin 2 → A₁)
    let valid := fun r : R => N • r.2.1 = r.1.val • P₀ ∧ (∀ j, N • r.2.2.1 j = 0) ∧ (∀ j, N • r.2.2.2 j = 0)
    let V := fun r : R => vec r.1 r.2.1 r.2.2.1 r.2.2.2
    let Y := fun (r : R) (i : I) (j : upperMarks i) =>
      gridParameter (markedShort (g₂ true) (g₃ true)) (φ₁ (mark i j)) *
        tor r.1 r.2.1 r.2.2.1 r.2.2.2 (.inl i) j
    (∀ w : InfinitePlace F, ∀ i : I, ArchRowGrid w.embedding β₁ (fun y => markedX (φ₁ y))
      (mark i) valid (fun r => base i r.2.1) (fun r => V r (.inl i)) (fun r => Y r i)
      C L H (Fintype.card (Option (Bool × upperMarks i)))) →
    (∀ w : InfinitePlace F, ∀ j : Fin 2, ArchRowGrid w.embedding β₁ (fun y => markedX (φ₁ y))
      (fun k : Empty => k.elim) valid (fun r => r.2.2.2 j) (fun r => V r (.inr (true,j))) (fun _ k => k.elim)
      C L 1 1) →
    (∀ w : InfinitePlace F, ∀ j : Fin 2, ArchRowGrid w.embedding β₀ (fun y => markedX (φ₀ y))
      (fun k : Empty => k.elim) valid (fun r => r.2.2.1 j) (fun r => V r (.inr (false,j))) (fun _ k => k.elim)
      C L 1 1) →
    ∃ (marked : InfinitePlace F → I → A₁ → Prop)
      (moving : InfinitePlace F → Fin 2 → A₁ → Prop)
      (fixedArch : InfinitePlace F → Fin 2 → A₀ → Prop),
    (∀ w i (x : A₁) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, marked w i (x + (β₁.symm (e a)).val)) ∧
    (∀ w j (x : A₁) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, moving w j (x + (β₁.symm (e a)).val)) ∧
    (∀ w j (x : A₀) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, fixedArch w j (x + (β₀.symm (e a)).val)) ∧
    ∀ (w : InfinitePlace F) (r : ZMod N) z (a : Fin 2 → A₀) (b : Fin 2 → A₁),
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • b j = 0) →
      (∀ i, marked w i (base i z)) → (∀ j, moving w j (b j)) → (∀ j, fixedArch w j (a j)) →
      let ok := manyNodeDoubleGood (fun z i => base i z) mark r z a b
      let u := gridPhysical (J:=Labels WindowLabels) (L:=F) (markedShort (g₂ true) (g₃ true)) r.val N (fun i => φ₁ (combined (fun i => base i z) (fun _ => b) i))
        (fun i j => φ₁ (marks mark i j)) (manyNodeMarkedVector (vec r z a b)) (tor r z a b)
      let v := gridPhysical (J:=NoLabels) (L:=F) (markedShort (g₂ false) (g₃ false)) r.val N (fun i => φ₀ (a i))
        (fun _ j => Empty.elim j) (fun i => vec r z a b (.inr (false,i))) (fun _ j => Empty.elim j)
      (∀ i, ‖w.embedding (ratio (point ok u) i)‖ ≤ Real.exp (C₁*(1+Real.log N))) ∧
      (∀ i, ‖w.embedding (ratio (point ok v) i)‖ ≤ Real.exp (C₀*(1+Real.log N))) := by
  obtain ⟨C₁,h₁,right⟩ := chainNodeArchRatio (J:=Labels WindowLabels) (g₂ true) (g₃ true) (marks u) (marks t) C L H hc hl hh
  obtain ⟨C₀,h₀,left⟩ := chainNodeArchRatio (J:=NoLabels) (g₂ false) (g₃ false) (fun _ j => j.elim) (fun _ j => j.elim) C L 1 hc hl le_rfl
  refine ⟨C₁,C₀,h₁,h₀,?_⟩
  intro F Z A₀ A₁ _ _ _ _ _ _ N _ P₀ β₀ β₁ base φ₀ φ₁ inj₀ inj₁ mark hn hu ht vec tor pole hp hj R valid V Y hm hmove hf
  refine ⟨(fun w i => ArchRowPrice w.embedding β₁ (fun y => markedX (φ₁ y)) (mark i) valid
    (fun r => base i r.2.1) (fun r => V r (.inl i)) (fun r => Y r i) C L H),
    (fun w j => ArchRowPrice w.embedding β₁ (fun y => markedX (φ₁ y)) (fun k : Empty => k.elim) valid
      (fun r => r.2.2.2 j) (fun r => V r (.inr (true,j))) (fun _ k => k.elim) C L 1),
    (fun w j => ArchRowPrice w.embedding β₀ (fun y => markedX (φ₀ y)) (fun k : Empty => k.elim) valid
      (fun r => r.2.2.1 j) (fun r => V r (.inr (false,j))) (fun _ k => k.elim) C L 1),?_,?_,?_,?_⟩
  · intro w i x e
    obtain ⟨b,hb,h⟩ := hm w i x e
    exact ⟨b,hb.trans (hj i),h⟩
  · intro w i x e
    obtain ⟨b,hb,h⟩ := hmove w i x e
    exact ⟨b,hb.trans hp,h⟩
  · intro w i x e
    obtain ⟨b,hb,h⟩ := hf w i x e
    exact ⟨b,hb.trans hp,h⟩
  intro w r z a b hz ha hb good move fixed ok u' v'
  let row : R := (r,z,a,b)
  have hr : valid row := ⟨hz,ha,hb⟩
  constructor
  · refine right w.embedding β₁ φ₁ inj₁ (marks mark) valid
      (fun r => combined (fun i => base i r.2.1) (fun _ => r.2.2.2))
      (fun r => manyNodeMarkedVector (V r)) (fun r => tor r.1 r.2.1 r.2.2.1 r.2.2.2)
      (fun r => r.1) ?_ ?_ ?_ row hr ?_ ok
    · rintro (i|j) k
      · exact hn i k
      · exact Empty.elim k
    · rintro (i|j) k
      · exact hu i k
      · exact Empty.elim k
    · rintro (i|j) k
      · exact ht i k
      · exact Empty.elim k
    · rintro (i|⟨s,j⟩)
      · exact good i
      · intro l h e
        obtain ⟨hv,_,hx,hy,_⟩ := move j l h e
        refine ⟨?_,fun k => Empty.elim k,hx,hy,fun k => Empty.elim k⟩
        cases s <;> exact hv
  · have he : (fun (_ : Fin 2) (k : Empty) => φ₀ (Empty.elim k)) =
        (fun (_ : Fin 2) (k : Empty) => Empty.elim k) := by
      funext _ k
      exact k.elim
    unfold v'
    rw [← he]
    refine left w.embedding β₀ φ₀ inj₀ (fun _ k => k.elim) valid
      (fun r => r.2.2.1) (fun r i => V r (.inr (false,i))) (fun _ _ k => k.elim)
      (fun r => r.1) (fun _ k => k.elim) (fun _ k => k.elim) (fun _ k => k.elim) row hr ?_ ok
    intro i l h e
    obtain ⟨hv,_,hx,hy,_⟩ := fixed i l h e
    exact ⟨hv,fun k => Empty.elim k,hx,hy,fun k => Empty.elim k⟩
#print axioms chainNodeArchPrices
end Q484.JointCrystal
