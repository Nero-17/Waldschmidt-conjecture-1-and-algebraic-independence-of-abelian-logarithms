import JPackIndependentTranslation
namespace Q484.JointCrystal
variable {H A B : Type*} [Group H] [AddCommGroup A] [AddCommGroup B]

def externalConjugation (G : Subgroup H) [G.Normal] (s : H) (x : G) : G :=
  ⟨s*x.val*s⁻¹,Subgroup.Normal.conj_mem x.val x.property s⟩

theorem external_sign_lift {p : ℕ} [Fact p.Prime] [Module (ZMod p) A]
    (G : Subgroup H) [G.Normal] (s : H)
    (f : G →* Multiplicative A) (g : G →* Multiplicative B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h2 : (2 : ZMod p) ≠ 0)
    (hs : ∀ x, f (externalConjugation G s x) = (f x)⁻¹ ∧
      g (externalConjugation G s x) = g x)
    (a : A) (b : B) :
    ∃ x : G, f x = Multiplicative.ofAdd a ∧ g x = Multiplicative.ofAdd b := by
  have hd : Function.Surjective (fun y : A => (2 : ℕ) • y) := by
    intro y
    refine ⟨(2 : ZMod p)⁻¹ • y,?_⟩
    change (2 : ℕ) • ((2 : ZMod p)⁻¹ • y) = y
    rw [two_smul,← two_smul (ZMod p),smul_smul,mul_inv_cancel₀ h2,one_smul]
  obtain ⟨x,hx⟩ := joint_translations_of_sign f g hf hg hd (externalConjugation G s) hs
    (Multiplicative.ofAdd a,Multiplicative.ofAdd b)
  exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩

end Q484.JointCrystal
