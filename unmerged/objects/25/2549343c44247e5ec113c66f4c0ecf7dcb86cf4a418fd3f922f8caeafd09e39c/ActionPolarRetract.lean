import Q484.Geometry.AbelianTopology

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Complementary abelian subvariety and the addition isogeny (Milne, AVs, 12.1). -/
def ActionComplement (L : Type) [Field L] : Prop :=
  ∀ (B C : AbelianVariety L) (i : C.variety ⟶ B.variety) [IsMonHom i],
    IsClosedImmersion i.left →
    ∃ (D P : AbelianVariety L) (j : D.variety ⟶ B.variety) (_ : IsMonHom j)
      (p : P.variety ⟶ C.variety) (_ : IsMonHom p) (q : P.variety ⟶ D.variety)
      (_ : IsMonHom q), Nonempty (IsLimit (BinaryFan.mk p q)) ∧
      IsMonHom ((p ≫ i) * (q ≫ j)) ∧ IsFinite ((p ≫ i) * (q ≫ j)).left ∧
      Surjective ((p ≫ i) * (q ≫ j)).left

/-- The quasi-inverse of a finite surjective homomorphism (Milne, AVs, after 8.1). -/
def ActionIsogenyInverse (L : Type) [Field L] : Prop :=
  ∀ (P B : AbelianVariety L) (f : P.variety ⟶ B.variety) [IsMonHom f],
    IsFinite f.left → Surjective f.left →
    ∃ (g : B.variety ⟶ P.variety) (_ : IsMonHom g) (n : ℕ),
      0 < n ∧ f ≫ g = P.multiplication (n:ℤ)

theorem actionPolarRetract {L : Type} [Field L]
    (complement : ActionComplement L) (inverse : ActionIsogenyInverse L) :
    ∀ (B C : AbelianVariety L) (i : C.variety ⟶ B.variety) [IsMonHom i],
        IsClosedImmersion i.left → ∃ (r : B.variety ⟶ C.variety) (_ : IsMonHom r) (n : ℕ),
          0 < n ∧ i ≫ r = C.multiplication (n:ℤ) := by
  intro B C i hi hc
  obtain ⟨D,P,j,hj,p,hp,q,hq,⟨lim⟩,hf,fin,sur⟩ := complement B C i hc
  obtain ⟨g,hg,n,hn,inv⟩ := inverse P B _ fin sur
  let c := BinaryFan.mk (𝟙 C.variety) (1 : C.variety ⟶ D.variety)
  let u : C.variety ⟶ P.variety := lim.lift c
  have h₁ : u ≫ p = 𝟙 C.variety := lim.fac c ⟨WalkingPair.left⟩
  have h₂ : u ≫ q = 1 := lim.fac c ⟨WalkingPair.right⟩
  have hu : u ≫ ((p ≫ i) * (q ≫ j)) = i := by
    rw [MonObj.comp_mul, ← Category.assoc, h₁, ← Category.assoc, h₂]
    simp only [MonObj.one_comp, mul_one]
    exact Category.id_comp i
  refine ⟨g ≫ p, inferInstance,n,hn,?_⟩
  rw [← hu, Category.assoc, ← Category.assoc ((p ≫ i) * (q ≫ j)), inv,
    ← Category.assoc]
  have huMul : u ≫ P.multiplication (n:ℤ) = ((n:ℤ) • Additive.ofMul u).toMul := P.multiplication_apply _ (Additive.ofMul u)
  rw [huMul]
  unfold AbelianVariety.multiplication
  rw [natCast_zsmul, natCast_zsmul]
  clear inv hn huMul
  induction n with
  | zero =>
    rw [zero_smul,zero_smul]
    exact MonObj.one_comp p
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul]
    change (((n • Additive.ofMul u).toMul * u) ≫ p) = (n • Additive.ofMul (𝟙 C.variety)).toMul * 𝟙 C.variety
    rw [MonObj.mul_comp,ih,h₁]

#print axioms actionPolarRetract
end Q484.HeightFull
