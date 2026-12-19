import Q484.JointCrystal.ManyNode

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull MvPolynomial Filter
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ] {D : ℕ}

def manyGridValueOver (K : Type) [Field K] [CharZero K]
    (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) (y : ManyNode σ D) : K :=
  aeval (manyEntries Empty.elim (manyNodeMatrix K y)) p

def manyGridValue (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) (y : ManyNode σ D) : ℂ :=
  manyGridValueOver ℂ p y

def manyAnchorValue (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) (a : σ → Fin 5 → ℕ) : ℂ :=
  aeval (manyEntries Empty.elim (fun s => fiveShears (fun t => (a s t : ℂ)))) p

theorem manyGridValue_anchor (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) (y : ManyNode σ D) :
    manyGridValue p y = manyAnchorValue p (manyNodeNat y) := rfl

theorem manyNode_eventually (a : σ → Fin 5 → ℕ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    ∀ᶠ r in atTop, ∃ y : ManyNode σ (m r), manyNodeNat y = a := by
  filter_upwards [hm.eventually (eventually_ge_atTop
    (Finset.univ.sup fun s => Finset.univ.sup (a s)))] with r hr
  apply manyNode_exists
  intro s t
  exact (Finset.le_sup (f := a s) (Finset.mem_univ t)).trans
    ((Finset.le_sup (f := fun i => Finset.univ.sup (a i)) (Finset.mem_univ s)).trans hr)

theorem manyGridValue_readout {h : ℕ} (p : MvPolynomial (Empty ⊕ Slots σ) ℚ)
    (R : Form σ h) (hR : ∀ (F : Frame ℂ) (U : σ → Frame ℂ), F.det ≠ 0 →
      R (pairColumn h F U) = F.det ^ h *
        aeval (manyEntries Empty.elim (fun i => F⁻¹ * U i)) p)
    (F : Frame ℂ) (hf : F.det ≠ 0) (y : ManyNode σ D) :
    R (pairColumn h F (fun i => F * manyNodeMatrix ℂ y i)) = F.det ^ h * manyGridValue p y := by
  rw [hR F _ hf, show (fun i => F⁻¹ * (F * manyNodeMatrix ℂ y i)) = manyNodeMatrix ℂ y from
    funext fun i => readingFrame F (manyNodeMatrix ℂ y i) hf]
  rfl

end
end Q484.JointCrystal
