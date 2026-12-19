import Q484.Katz.Entry77GridRepeat
namespace Q484.Katz
open Q484.CrystalFull Q484.JointCrystal Q484.Height.MarkedProjection
variable {d N : ℕ} [NeZero N] {M : Type} [Field M]
theorem entry77GridRepeatPrice (h : Fin d ≃ Letter Unit)
    (v : Multiplicative (Fin (d+1) → ZMod N) → Values (F:=M) Entry77Labels) (B' z : ℕ)
    (hx : ∀ (σ : M →+* ℂ) y, ‖σ (v y).X‖ ≤ (B':ℝ))
    (hw : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).W i)‖ ≤ (B':ℝ))
    (hw' : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).W' i)‖ ≤ (B':ℝ))
    (hb : ∀ (σ : M →+* ℂ) y i, ‖σ ((v y).B i)‖ ≤ (B':ℝ))
    (hxI : ∀ y, IsIntegral ℤ ((z:M)*(v y).X))
    (hwI : ∀ y i, IsIntegral ℤ ((z:M)*(v y).W i))
    (hw'I : ∀ y i, IsIntegral ℤ ((z:M)*(v y).W' i))
    (hbI : ∀ y i, IsIntegral ℤ ((z:M)*(v y).B i)) :
    let w := entry77GridRepeat h v
    (∀ (σ : M →+* ℂ) y, ‖σ (w y).X‖ ≤ (B':ℝ)) ∧
    (∀ (σ : M →+* ℂ) y i, ‖σ ((w y).W i)‖ ≤ (B':ℝ)) ∧
    (∀ (σ : M →+* ℂ) y i, ‖σ ((w y).W' i)‖ ≤ (B':ℝ)) ∧
    (∀ (σ : M →+* ℂ) y i, ‖σ ((w y).B i)‖ ≤ (B':ℝ)) ∧
    (∀ y, IsIntegral ℤ ((z:M)*(w y).X)) ∧
    (∀ y i, IsIntegral ℤ ((z:M)*(w y).W i)) ∧
    (∀ y i, IsIntegral ℤ ((z:M)*(w y).W' i)) ∧
    (∀ y i, IsIntegral ℤ ((z:M)*(w y).B i)) :=
  ⟨hx,fun σ y i => hw σ (entry77GridRepeatAt h y i) (none,i.2),
    fun σ y i => hw' σ (entry77GridRepeatAt h y i) (none,i.2),
    fun σ y i => hb σ (entry77GridRepeatAt h y i) (none,i.2),hxI,
    fun y i => hwI (entry77GridRepeatAt h y i) (none,i.2),
    fun y i => hw'I (entry77GridRepeatAt h y i) (none,i.2),
    fun y i => hbI (entry77GridRepeatAt h y i) (none,i.2)⟩
#print axioms entry77GridRepeatPrice
end Q484.Katz
