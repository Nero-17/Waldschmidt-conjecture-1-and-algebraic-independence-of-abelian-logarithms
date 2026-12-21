import Q484.HeightFull.PicIdealBiaffine

namespace Q484.HeightFull
open scoped TensorProduct
variable {S L : Type*} [CommRing S] [Field L]

/-- One fixed rational unit and its representative in the actual local ring. -/
def PicIdealGerm (φ : S →+* L) (z : Lˣ) (P : Ideal S) [P.IsPrime] : Prop :=
  ∃ ρ : Localization.AtPrime P →+* L,
    (∀ a, ρ (algebraMap S (Localization.AtPrime P) a) = φ a) ∧
    ∃ d : (Localization.AtPrime P)ˣ, ρ d.val = z.val

theorem picIdealGenericDenominator {A : Type*} [CommRing A] (i : A →+* S)
    (φ : S →+* L) (s : S) (z : Lˣ)
    (germ : ∀ (P : Ideal S) [P.IsPrime], s ∉ P →
      (∀ a, φ (i a) ≠ 0 → i a ∉ P) → PicIdealGerm φ z P)
    (w : L) (hw : w = z.val ∨ w = (z⁻¹).val) :
    ∃ (a : A) (n : ℕ) (x : S), φ (i a) ≠ 0 ∧ φ x = φ (i a) * (φ (s^n) * w) := by
  let I : Ideal S := {
    carrier := {d | ∃ x, φ x = φ d * w}
    zero_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro a b ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x+y,by rw [map_add,map_add,hx,hy,add_mul]⟩
    smul_mem' := by
      rintro a b ⟨x,hx⟩
      exact ⟨a*x,by rw [smul_eq_mul,map_mul,map_mul,hx,mul_assoc]⟩ }
  let M : Submonoid S := {
    carrier := {d | ∃ (a : A) (n : ℕ), φ (i a) ≠ 0 ∧ d = i a * s^n}
    one_mem' := ⟨1,0,by simp,by simp⟩
    mul_mem' := by
      rintro _ _ ⟨a,n,ha,rfl⟩ ⟨b,m,hb,rfl⟩
      exact ⟨a*b,n+m,by rw [map_mul,map_mul]; exact mul_ne_zero ha hb,
        by rw [map_mul,pow_add]; ring⟩ }
  by_contra no
  have dis : Disjoint (I : Set S) (M : Set S) := by
    apply Set.disjoint_left.mpr
    rintro q ⟨x,hx⟩ ⟨a,n,ha,rfl⟩
    exact no ⟨a,n,x,ha,by rw [hx,map_mul,mul_assoc]⟩
  obtain ⟨P,hP,le,hdis⟩ := Ideal.exists_le_prime_disjoint I M dis
  letI : P.IsPrime := hP
  have avoid (x : S) (hx : x ∈ M) : x ∉ P := fun h => Set.disjoint_left.mp hdis h hx
  have hs : s ∉ P := avoid s ⟨1,1,by simp,by simp⟩
  have hi (a : A) (ha : φ (i a) ≠ 0) : i a ∉ P := by
    apply avoid
    exact ⟨a,0,ha,by simp⟩
  obtain ⟨ρ,base,u,hu⟩ := germ P hs hi
  have lift : ∃ v : Localization.AtPrime P, ρ v = w := by
    rcases hw with rfl|rfl
    · exact ⟨u.val,hu⟩
    · refine ⟨(u⁻¹).val,mul_left_cancel₀ z.ne_zero ?_⟩
      have e : z.val * (z⁻¹).val = 1 := z.val_inv
      have f : u.val * (u⁻¹).val = 1 := u.val_inv
      rw [e,← hu,← map_mul,f,map_one]
  obtain ⟨v,hv⟩ := lift
  obtain ⟨⟨x,d⟩,eq⟩ := IsLocalization.surj P.primeCompl v
  change v * algebraMap S (Localization.AtPrime P) d.val = algebraMap S (Localization.AtPrime P) x at eq
  apply (show d.val ∉ P from d.property)
  apply le
  refine ⟨x,?_⟩
  rw [← base,← eq,map_mul,hv,base,mul_comm]

variable {K A B R : Type*} [Field K] [CommRing A] [IsDomain A] [CommRing B]
  [Algebra K A] [Algebra K B] [CommRing R]

/-- Regularity of the same rational unit along both generic fibres on D(s)
gives a unit in every intermediate chart ring in which s is invertible. -/
theorem picIdealGenericUnit (ι : A ⊗[K] B →+* R) (ψ : R →+* L) (hψ : Function.Injective ψ)
    (φ : A ⊗[K] B →+* L) (inj : Function.Injective φ) (comm : ∀ x, ψ (ι x) = φ x)
    (s : A ⊗[K] B) (hs : IsUnit (ι s)) (z : Lˣ)
    (germ : ∀ (P : Ideal (A ⊗[K] B)) [P.IsPrime], s ∉ P →
      ((∀ a : A, φ (a ⊗ₜ[K] 1) ≠ 0 → a ⊗ₜ[K] (1:B) ∉ P) ∨
       (∀ b : B, φ (1 ⊗ₜ[K] b) ≠ 0 → (1:A) ⊗ₜ[K] b ∉ P)) → PicIdealGerm φ z P) :
    ∃ d : Rˣ, ψ d.val = z.val := by
  apply picIdealBiaffineUnit ι ψ hψ φ inj comm z
  intro w hw
  obtain ⟨a,n,x,ha,hx⟩ := picIdealGenericDenominator
    (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] B).toRingHom φ s z
    (fun P _ hp h => germ P hp (Or.inl h)) w hw
  obtain ⟨b,m,y,hb,hy⟩ := picIdealGenericDenominator
    (Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B).toRingHom φ s z
    (fun P _ hp h => germ P hp (Or.inr h)) w hw
  change φ (a ⊗ₜ[K] 1) ≠ 0 at ha
  change φ x = φ (a ⊗ₜ[K] 1) * (φ (s^n) * w) at hx
  change φ y = φ (1 ⊗ₜ[K] b) * (φ (s^m) * w) at hy
  refine ⟨a,b,s^(n+m),x*s^m,y*s^n,by rw [map_pow]; exact hs.pow _,?_,hb,?_,?_⟩
  · intro h
    exact ha (by simp [h])
  · rw [map_mul,hx,pow_add,map_mul]; ring
  · rw [map_mul,hy,pow_add,map_mul]; ring

#print axioms picIdealGenericDenominator
#print axioms picIdealGenericUnit
end Q484.HeightFull
