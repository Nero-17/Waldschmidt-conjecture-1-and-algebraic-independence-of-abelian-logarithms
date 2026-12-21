import Q484.SignedFull.KatoPointKernel34
import Q484.SignedFull.KatoLinear28

namespace Q484.Signed
open Q484.Height
noncomputable section
variable (p : ℕ) [Fact p.Prime] (E : Type*) [AddCommGroup E]

def katoPointModule36 (n : ℕ) : Module ℤ_[p] (killedBy (p^n) E) := by
  letI : Module (ZMod (p^n)) (killedBy (p^n) E) :=
    AddCommGroup.zmodModule (fun x => Subtype.ext x.property)
  exact Module.compHom _ (PadicInt.toZModPow n)

theorem katoPointLevelSep36 (n : ℕ) (x : killedBy (p^n) E)
    (hx : ∀ i : ℕ, ∃ y : killedBy (p^n) E, (p^i : ℕ) • y = x) : x = 0 := by
  obtain ⟨y,rfl⟩ := hx n
  exact Subtype.ext y.property

attribute [local instance] katoPointModule36

def katoPointDownLinear36 (n : ℕ) :
    killedBy (p^(n+1)) E →ₗ[ℤ_[p]] killedBy (p^n) E :=
  katoLinear28 (p := p) (katoPointDown32 p n E) (katoPointLevelSep36 p E n)

def katoPointSubmodule36 :
    Submodule ℤ_[p] (∀ n : ℕ, killedBy (p^n) E) where
  toAddSubmonoid := (katoTateActual28 p E).toAddSubmonoid
  smul_mem' := by
    intro a t ht n
    have h : katoPointDownLinear36 p E n (t (n+1)) = t n := Subtype.ext (ht n)
    have he := (katoPointDownLinear36 p E n).map_smul a (t (n+1))
    rw [h] at he
    exact congrArg (fun z : killedBy (p^n) E => z.val) he

def katoTateModule36 : Module ℤ_[p] (katoTateActual28 p E) :=
  inferInstanceAs (Module ℤ_[p] ↥(katoPointSubmodule36 p E))

theorem katoPointLinear36 (n : ℕ) (a : ℤ_[p]) (x : katoTateActual28 p E) :
    letI := katoTateModule36 p E
    katoPointProjection33 p E n (a • x) = a • katoPointProjection33 p E n x := by
  letI := katoTateModule36 p E
  exact (katoLinear28 (p := p) (katoPointProjection33 p E n)
    (katoPointLevelSep36 p E n)).map_smul a x

#print axioms katoPointLinear36
end
end Q484.Signed
