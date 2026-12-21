import JPackSimultaneousKummer
namespace Q484.JointCrystal

theorem joint_translations_of_sign
    {G A B : Type*} [Group G] [AddCommGroup A] [AddCommGroup B]
    (f : G →* Multiplicative A) (g : G →* Multiplicative B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h2 : Function.Surjective (fun a : A => (2 : ℕ) • a))
    (σ : G → G) (hs : ∀ x, f (σ x) = (f x)⁻¹ ∧ g (σ x) = g x) :
    Function.Surjective (fun x : G => (f x,g x)) := by
  have separate (a : Multiplicative A) : ∃ x : G, f x = a ∧ g x = 1 := by
    obtain ⟨b,hb⟩ := h2 a.toAdd
    obtain ⟨x,hx⟩ := hf (Multiplicative.ofAdd b)
    refine ⟨x * (σ x)⁻¹,?_,?_⟩
    · rw [map_mul,map_inv,(hs x).1,inv_inv,hx]
      change Multiplicative.ofAdd (b+b) = a
      have hb' : b+b = a.toAdd := by simpa only [two_smul] using hb
      exact congrArg Multiplicative.ofAdd hb'
    · rw [map_mul,map_inv,(hs x).2,mul_inv_cancel]
  rintro ⟨a,b⟩
  obtain ⟨y,hy⟩ := hg b
  obtain ⟨x,hx,hx'⟩ := separate (a * (f y)⁻¹)
  refine ⟨x*y,?_⟩
  change (f (x*y),g (x*y)) = (a,b)
  rw [map_mul,map_mul,hx,hx',hy,mul_assoc,inv_mul_cancel,mul_one,one_mul]

end Q484.JointCrystal
