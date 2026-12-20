import Q484.SignedFull.SinglePoincareNormalizedV7
import Q484.SignedFull.SingleJointRootFamily33

namespace Q484.Height
open Filter Q484.Main Q484.Signed Q484.Scales Q484.Crystal Q484.Stopping Q484.Readout
open Q484.CompareFull.Split
open scoped Classical

def singleFamilyAt35 (n n' : ℕ) (h : n = n') [NeZero n] : Prop :=
  ∀ (d : ℕ) {K L : Type} [Field K] [NumberField K] [Field L] [Algebra L K]
    (τ : K →ₐ[ℚ] ℂ),
    let Y := Multiplicative (Fin d → ZMod n)
    let Y' := Multiplicative (Fin d → ZMod n')
    let move := fun x : Y => Multiplicative.ofAdd (singleZModCast30 h ∘ x.toAdd)
    ∀ (root : ZMod n ≃+ killedBy n (Additive Kˣ))
      (ζ : K) (χ : Y → Y →* Kˣ) (changeRoot : (K →ₐ[ℚ] ℂ) → (ZMod n ≃+ ZMod n)),
      τ ζ = ZMod.stdAddChar (1 : ZMod n) →
      (∀ x y, (χ x y : K) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ((root ((changeRoot τ).symm 1)).val.toMul : K) = ζ →
      (∀ (σ : K →ₐ[ℚ] ℂ) t, σ ((root t).val.toMul : K) =
        Complex.exp ((↑(changeRoot σ t).val : ℂ) * (2 * Real.pi * Complex.I / (n:ℂ)))) →
      ∃ (z : (K →ₐ[ℚ] ℂ) → K) (c : (K →ₐ[ℚ] ℂ) → Y → Y →* Kˣ)
        (c' : (K →ₐ[ℚ] ℂ) → Y' → Y' →* Kˣ),
        z τ = ζ ∧ c τ = χ ∧ (∀ x y, c' τ (move x) (move y) = χ x y) ∧
        (∀ σ : K →ₐ[ℚ] ℂ, σ (z σ) = ZMod.stdAddChar (1 : ZMod n) ∧
          z σ ^ n' = 1 ∧ Function.Injective (c' σ) ∧
          (∀ x y, (c' σ x y : K) = z σ ^ (dotProduct x.toAdd y.toAdd).val) ∧
          ∀ x y, c' σ (move x) (move y) = c σ x y) ∧
        ∀ (g : K ≃ₐ[L] K) (σ : K →ₐ[ℚ] ℂ), (∀ a, σ a = τ (g a)) →
          g (z σ) = ζ ∧ ∀ x y, g (c' σ (move x) (move y) : K) = (χ x y : K)

theorem singleFamilySample35 {A B : Type} [Fintype A] [Fintype B]
    {F : Set (A → ℤ)} {G : Set (B → ℤ)} {P : Finset ℕ} {q m : ℕ}
    (hf : m = sampledIndex F P q) (hg : m = sampledIndex G P q)
    (k : ℕ) [NeZero (m ^ k)] :
    singleFamilyAt35 (m ^ k) (sampledIndex G P q ^ k)
      (congrArg (fun i : ℕ => i ^ k) hg) := by
  subst m
  intro d K L _ _ _ _ τ
  exact singleJointRootFamily33 (F:=F) (P:=P) (q:=q) (L:=L) rfl hg k d τ

set_option maxHeartbeats 3500000 in
theorem singleNormalizedFamily35 {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (r₀ : ℕ) (row col : J → I) (sign n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : I → ℂ × ℂ) (z : J → ℂ) (u : I → ℂ × ℂ) (c : J → ℂ) (hU : U.det ≠ 0)
    {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I J (2*r₀))
      markStopped r₀ d (markNormalized row col sign n U v z u c) (cutoff b t) (level b d t) (j t))
    (hk : 2 ≤ 2*r₀) (p : ℕ) (hp : p.Prime) :
    let d := Fintype.card (MarkWord I J (2*r₀))
    let h := pureCoordinates (2*r₀) (markNormalized row col sign n U v z u c)
    let e := fun _ : Fin (2*r₀) => (Sum.inl () : SingleCol I J)
    let F := fun t => stageForms (symmetryForms (Col I J) (2*r₀)) h (cutoff b t)
      (stageError d (level b d t)) (j t)
    let P := scaledPool b j
    ∃ seq aux : ℕ → ℕ, PaperScale seq (fun t => degree b t (j t)) ∧
      (∀ t, NeZero (seq t ^ (2*r₀))) ∧ (∀ t, aux t ∣ seq t ^ (2*r₀)) ∧
      (∀ t, ∀ l : ↥(P t), l.val ∣ seq t ^ (2*r₀)) ∧
      ∀ᶠ t in atTop, seq t = sampledIndex (F t) (P t) (aux t) ∧
        ConditionedAt (selectCol ∘ e) h (F t) (P t) p (2*r₀)
          (stageSize d (level b d t) (j t)) (aux t) ∧
        seq t = sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) (aux t) ∧
        ConditionedAt e (fun a => h (selectCol ∘ a)) (singlePullForms28 (2*r₀) (F t))
          (P t) p (2*r₀) (stageSize d (level b d t) (j t)) (aux t) ∧
        ∃ hg : seq t = sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) (aux t),
          ∃ hn : NeZero (seq t ^ (2*r₀)),
            @singleFamilyAt35 (seq t ^ (2*r₀))
              (sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) (aux t) ^ (2*r₀))
              (congrArg (fun i : ℕ => i ^ (2*r₀)) hg) hn := by
  intro d h e F P
  obtain ⟨seq,aux,hscale,hnz,haux,hpool,hs⟩ :=
    singlePoincareNormalizedV7 r₀ row col sign n U v z u c hU hb stop hk p hp
  refine ⟨seq,aux,hscale,hnz,haux,hpool,?_⟩
  filter_upwards [hs] with t ht
  haveI := hnz t
  exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,ht.2.2.1,hnz t,
    singleFamilySample35 ht.1 ht.2.2.1 (2*r₀)⟩

#print axioms singleNormalizedFamily35
end Q484.Height
