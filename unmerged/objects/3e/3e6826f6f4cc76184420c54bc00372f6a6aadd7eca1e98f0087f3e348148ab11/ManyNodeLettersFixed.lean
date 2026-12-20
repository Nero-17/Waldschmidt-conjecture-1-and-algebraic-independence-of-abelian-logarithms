import Q484.SingleCrystal.ChainShiftInput
import Q484.SingleCrystal.ChainShiftHeight
import Q484.JointCrystal.CurveBoxCharacter
namespace Q484.JointCrystal
open Q484.Compression Q484.PositiveSection Q484.MovingCompare Q484.Smooth Q484.Corners Q484.Upper Q484.Scales
open scoped Classical
set_option maxHeartbeats 380000
set_option pp.explicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def NodeWordBound (X Ξ K : Type) [Fintype X] [DecidableEq X] [Field K] [NumberField K]
    (k cc : ℕ) (R budget : ℝ) (Z : Ξ → Matrix X X K) : Prop :=
      ∃ corr : Matrix X X K,
        ((1-corr).rank:ℝ) * R^29 ≤ Fintype.card X * (8 * (cc:ℝ)) ∧
        ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List Ξ),
          (∀ t z, (digits t z).length ≤ k * (3 * 2^k)) →
          Nonempty (WordSize (n := n) (l := l) x (fun a => Z a * corr) digits budget ((2:ℝ)^budget))

theorem NodeWordBound.transfer {X Ξ K : Type} [f : Fintype X] {d₁ d₂ : DecidableEq X}
    [Field K] [NumberField K] {k cc : ℕ} {R budget : ℝ} {Z : Ξ → Matrix X X K}
    (h : @NodeWordBound X Ξ K f d₁ _ _ k cc R budget Z) :
    @NodeWordBound X Ξ K f d₂ _ _ k cc R budget Z := by
  have he : d₁ = d₂ := Subsingleton.elim _ _
  subst d₂
  exact h

theorem manyNodeLettersFixed {K β σ S T : Type} [Field K] [NumberField K]
    [Fintype β] [DecidableEq β] [Nonempty β] [Fintype σ] [DecidableEq σ]
    {m k d J J₀ cc exponent N : ℕ} [NeZero k] [NeZero N] (hN : N = m^k) {R : ℝ}
    (hm : 1 ≤ m) (hexp : 29 ≤ exponent) (hr : 4 ≤ R) (hcc : (cc:ℝ) ≤ R)
    (hu : ((auxU k m/2 : ℕ):ℝ) ≤ R) (hlen : ((k*(3*2^k):ℕ):ℝ) ≤ R)
    (mix : CurveMixResult (Fin k) β σ N k d m J J₀ cc R
      ((m:ℝ)*R^((exponent+130:ℕ):ℝ)) ((m:ℝ)*R^((exponent+135:ℕ):ℝ)))
    (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (ζ : K) (hζ : ζ ^ N = 1)
    (χ : Fin k × β → Multiplicative (Fin d → ZMod N) → Multiplicative (Fin d → ZMod N) →* Kˣ) (hχ : ∀ a, Function.Injective (χ a)) :
    let G := Multiplicative (Fin d → ZMod N)
    let X := Subtype P₀ × ((RetainedBox full m J × (Fin k × β → G)) ×
      (Fin k × β → JetIndex d J₀))
    let Ξ := T × ((Fin k → ℤ) ⊕ Finset (Fin k))
    ∀ (raw : S → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (_ : CurveShiftInput m exponent cc R raw)
      (pick : Ξ × (Fin k × β) → S)
      (v : ↥(allSelections (Fin k) (β × Fin d)) → σ → K)
      (hdv : ∀ i j, v i j ∈ (integralClosure ℤ K).toSubring)
      (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ 1)
      (Q : Fin k × β → G → Fin d → ZMod N),
      0 < Fintype.card X → Fintype.card X ≤ 2^(auxU k m/2) →
      let sign := fun t : Ξ => Sum.elim (fun _ => (1:ℤ))
        (fun mask : Finset (Fin k) => -((-1:ℤ)^(k-mask.card))) t.2
      let Z := letterBlocks (Ξ:=Ξ) (k:=k) (K:=K) (G:=G) P₀ full m J J₀ Prod.snd sign (fun p => raw (pick p))
        v χ ζ Q
      let budget := (m:ℝ)*R^((exponent+135:ℕ):ℝ)
      NodeWordBound X Ξ K k cc R budget Z := by
  intro G X Ξ raw input pick v hdv hall Q hx hsize
  intro sign Z budget
  unfold NodeWordBound
  obtain ⟨shift,hshift,henv,hinf⟩ := input.install hm hexp hr hcc
  let shifted := fun t : Option S => Option.elim t 1 raw * shift
  have hdim : Fintype.card (JetIndex d J₀ × G) ≤ 2^(auxU k m/2) :=
    (curveShiftDimension (T := Fin k × β) (G := G) (J := JetIndex d J₀)
      (A := Subtype P₀) (B := RetainedBox full m J) hx).trans hsize
  have hraw := @curveShiftHeight K _ _ _ _ _ _ m (auxU k m/2) exponent (k*(3*2^k)) R
    hm hr hu hlen hdim shifted henv hinf
  have hg : Fintype.card G ≤ m^(k*d) := by
    rw [Fintype.card_congr (Multiplicative.toAdd : G ≃ (Fin d → ZMod N)),
      Fintype.card_fun, Fintype.card_fin, ZMod.card,hN, pow_mul]
  have hs : ∀ t : Ξ, ∀ mask, t.2 = Sum.inr mask → sign t = 1 ∨ sign t = -1 := by
    intro t mask he
    simp only [sign,he,Sum.elim_inr]
    rcases neg_one_pow_eq_or ℤ (k-mask.card) with h|h <;> simp [h]
  have mixed := mix (G := G) hg (K := K) (Ξ := Ξ) (S := S) (k₂ := k)
    P₀ full Prod.snd sign raw shift pick v
    χ ζ Q hs (by simpa only [Nat.cast_one,one_mul] using hdv) hall
    hχ hζ hsize hshift @hraw
  let C := globalBlocks (fun _ : Subtype P₀ => globalShiftJointField (RetainedBox full m J) (fun _ : Fin k × β => shift))
  refine ⟨C,?_⟩
  refine ⟨?_,mixed.2⟩
  convert mixed.1 using 5 <;> first | rfl | (ext i j; simp only [Matrix.sub_apply,Matrix.one_apply]; split <;> simp_all only [ite_true,ite_false])

end Q484.JointCrystal



