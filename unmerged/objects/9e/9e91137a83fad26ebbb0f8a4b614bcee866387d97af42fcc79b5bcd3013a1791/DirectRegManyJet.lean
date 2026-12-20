import Q484.JointCrystal.ManyActualEntryResidues
import Q484.JointCrystal.KernelMany

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.CrystalFull Q484.Crystal Q484.Criterion Matrix MvPolynomial
noncomputable section
variable {S E F K : Type} [Fintype S] [DecidableEq S] [NormedField E] [CharZero E]
    [Field F] [NumberField F] [Field K] {N k : ℕ}

def manySlot : Letter S → (Fin 2 × Fin 2) ⊕ Slots S
  | (none,i) => .inl i
  | (some s,i) => .inr (s,i)

def manyJetPoint (B : S → Frame E) (a : ManyNode S N) (fp fa : E) :
    Option (Letter S) → E :=
  fun j => j.elim (fp/fa) (manyEntries (fun i : Fin 2 × Fin 2 => (1 : Frame E) i.1 i.2)
    (fun s => (B s)⁻¹ * manyNodeMatrix E a s) ∘ manySlot)

theorem manyJetPoint_eq (B : S → Frame E) (a : ManyNode S N) (fp fa : E)
    (hb : ∀ s, (B s).det = 1) :
    manyJetPoint B a fp fa = manyWordPoint B a fp fa := by
  let y := manyEntries (fun i : Fin 2 × Fin 2 => (1 : Frame E) i.1 i.2)
    (fun s => (B s)⁻¹ * manyNodeMatrix E a s) ∘ manySlot
  have hy : manyJetBlock B *ᵥ y = manyJetBlock (manyNodeMatrix E a) *ᵥ manyDirection S E := by
    funext j
    rw [manyJetBlock,manyJetBlock,manyLeft_apply,manyLeft_apply]
    rcases j with ⟨_|s,i,l⟩
    · rfl
    · change (B s * ((B s)⁻¹ * manyNodeMatrix E a s)) i l = (manyNodeMatrix E a s * 1) i l
      rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (by rw [hb]; exact isUnit_one),one_mul,mul_one]
  funext j
  cases j with
  | none => rfl
  | some j =>
    change y j = ((manyJetBlock B).adjugate *ᵥ (manyJetBlock (manyNodeMatrix E a) *ᵥ manyDirection S E)) j
    rw [← hy,mulVec_mulVec,adjugate_mul,manyJetBlock_det B hb,one_smul,one_mulVec]

theorem manyJetPolynomial_eval (σ : F →+* K) (τ : K →+* E)
    (B : S → Frame E) (a : ManyNode S N) (fp fa : E) (hb : ∀ s, (B s).det = 1)
    (x : Option (Letter S) → K) (hx : ∀ j, τ (x j) = manyJetPoint B a fp fa j)
    (w : Words S k) :
    τ (MvPolynomial.eval x (MvPolynomial.map σ (manyWordPolynomial F k w))) =
      manyReceivingJet k B a fp fa w := by
  rw [manyJetPoint_eq B a fp fa hb] at hx
  exact manyWordPolynomial_eval σ τ B a fp fa hb x hx w

#print axioms manyJetPoint_eq
#print axioms manyJetPolynomial_eval
end
end Q484.Signed.Direct
