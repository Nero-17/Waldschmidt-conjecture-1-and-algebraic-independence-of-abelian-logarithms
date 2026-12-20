import Mathlib

namespace Q484.Height.IntegralTorus
open MvPolynomial
noncomputable section

variable (K ι : Type) [CommRing K]

def torusRelations : Ideal (MvPolynomial (ι × Bool) K) :=
  Ideal.span (Set.range fun i : ι =>
    X (i, true) * X (i, false) - (1 : MvPolynomial (ι × Bool) K))

abbrev torusRing := MvPolynomial (ι × Bool) K ⧸ torusRelations K ι

variable {K ι} {L : Type} [CommRing L] [Algebra K L]

def torusPoint (x : ι → Lˣ) : torusRing K ι →ₐ[K] L :=
  Ideal.Quotient.liftₐ (torusRelations K ι)
    (aeval (R := K) (fun p : ι × Bool =>
      if p.2 then (x p.1 : L) else (↑(x p.1)⁻¹ : L))) (by
        change torusRelations K ι ≤ RingHom.ker
          (aeval (R := K) (fun p : ι × Bool =>
            if p.2 then (x p.1 : L) else (↑(x p.1)⁻¹ : L))).toRingHom
        unfold torusRelations
        apply Ideal.span_le.mpr
        rintro _ ⟨i, rfl⟩
        apply RingHom.mem_ker.mpr
        simp)

def torusVariable (p : ι × Bool) : torusRing K ι :=
  Ideal.Quotient.mk (torusRelations K ι) (X p)

theorem torusVariable_mul (i : ι) :
    torusVariable (K := K) (i,true) * torusVariable (i,false) = 1 := by
  apply sub_eq_zero.mp
  unfold torusVariable
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (torusRelations K ι)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

def torusCoordinates (f : torusRing K ι →ₐ[K] L) (i : ι) : Lˣ :=
  ⟨f (torusVariable (i,true)), f (torusVariable (i,false)),
    by rw [← map_mul, torusVariable_mul, map_one],
    by rw [mul_comm, ← map_mul, torusVariable_mul, map_one]⟩

theorem torusPoint_var (x : ι → Lˣ) (p : ι × Bool) :
    torusPoint (K := K) x (torusVariable p) =
      if p.2 then (x p.1 : L) else (↑(x p.1)⁻¹ : L) := by
  exact aeval_X (R := K) (fun q : ι × Bool =>
    if q.2 then (x q.1 : L) else (↑(x q.1)⁻¹ : L)) p

/-- The affine coordinate algebra represents the split torus on all K-algebras. -/
def torusRepresentable : (ι → Lˣ) ≃ (torusRing K ι →ₐ[K] L) where
  toFun := torusPoint
  invFun := torusCoordinates
  left_inv x := by
    funext i
    apply Units.ext
    exact torusPoint_var (K := K) x (i, true)
  right_inv f := by
    let q := Ideal.Quotient.mkₐ K (torusRelations K ι)
    have h : (torusPoint (torusCoordinates f)).comp q = f.comp q := by
      apply MvPolynomial.algHom_ext
      rintro ⟨i, b⟩
      change torusPoint (torusCoordinates f) (torusVariable (K := K) (i,b)) =
        f (torusVariable (i,b))
      rw [torusPoint_var]
      cases b <;> rfl
    apply AlgHom.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun h a

end
end Q484.Height.IntegralTorus

open CategoryTheory AlgebraicGeometry

namespace Q484.Height.IntegralTorus
noncomputable section

variable (K : Type) [CommRing K] (R L : Type) [CommRing R] [CommRing L]
  [Algebra K R] [Algebra K L]

/-- The affine scheme over the base ring corresponding to a K-algebra. -/
abbrev algebraSpec : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R)))

def algebraSpecPoint (φ : R →ₐ[K] L) : algebraSpec K L ⟶ algebraSpec K R :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact φ.commutes a)

set_option backward.isDefEq.respectTransparency false in
theorem algebraSpecPoint_bijective : Function.Bijective (algebraSpecPoint K R L) := by
  constructor
  · intro φ ψ he
    have h : Spec.map (CommRingCat.ofHom φ.toRingHom) =
        Spec.map (CommRingCat.ofHom ψ.toRingHom) :=
      congrArg (fun p : algebraSpec K L ⟶ algebraSpec K R => p.left) he
    apply AlgHom.ext
    intro a
    exact ConcreteCategory.congr_hom (Spec.map_injective h) a
  · intro p
    obtain ⟨f, hf⟩ := Scheme.Spec.map_surjective
      (X := Opposite.op (CommRingCat.of L)) (Y := Opposite.op (CommRingCat.of R)) p.left
    change Spec.map f.unop = p.left at hf
    have hw := Over.w p
    change p.left ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) at hw
    rw [← hf, ← Spec.map_comp] at hw
    let φ : R →ₐ[K] L :=
      { f.unop.hom with
        commutes' := fun a => ConcreteCategory.congr_hom (Spec.map_injective hw) a }
    refine ⟨φ, ?_⟩
    apply Over.OverMorphism.ext
    exact hf

variable (Idx : Type)

abbrev schemeTorus : Over (Spec (.of K)) := algebraSpec K (torusRing K Idx)

/-- Points over any commutative K-algebra, including fields and dual numbers. -/
def schemeTorusPoints : (Idx → Lˣ) ≃ (algebraSpec K L ⟶ schemeTorus K Idx) :=
  (torusRepresentable (K := K) (ι := Idx) (L := L)).trans
    (Equiv.ofBijective _ (algebraSpecPoint_bijective K (torusRing K Idx) L))

theorem schemeTorusPoints_left (x : Idx → Lˣ) :
    (schemeTorusPoints K L Idx x).left =
      Spec.map (CommRingCat.ofHom (torusPoint (K := K) x).toRingHom) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem schemeTorusPoints_natural (φ : R →ₐ[K] L) (x : Idx → Rˣ) :
    algebraSpecPoint K R L φ ≫ schemeTorusPoints K R Idx x =
      schemeTorusPoints K L Idx (fun i => Units.map φ.toMonoidHom (x i)) := by
  have e : φ.comp (torusPoint (K := K) x) =
      torusPoint (K := K) (fun i => Units.map φ.toMonoidHom (x i)) := by
    apply (torusRepresentable (K := K) (ι := Idx) (L := L)).symm.injective
    funext i
    apply Units.ext
    change φ (torusPoint (K := K) x (torusVariable (i,true))) =
      torusPoint (K := K) (fun j => Units.map φ.toMonoidHom (x j)) (torusVariable (i,true))
    rw [torusPoint_var, torusPoint_var]
    rfl
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (torusPoint (K := K) x).toRingHom) = _
  rw [← Spec.map_comp]
  exact congrArg (fun f : torusRing K Idx →ₐ[K] L =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) e

end
end Q484.Height.IntegralTorus

open CategoryTheory AlgebraicGeometry
namespace Q484.Height.IntegralTorus
variable (O J : Type) [CommRing O]

noncomputable def baseIso : Over.mk (𝟙 (Spec (.of O))) ≅ algebraSpec O O :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ Spec.map (𝟙 (CommRingCat.of O)) = 𝟙 _
    rw [Spec.map_id, Category.id_comp])

noncomputable def unitSections :
    (J → Additive Oˣ) ≃ (Over.mk (𝟙 (Spec (.of O))) ⟶ schemeTorus O J) :=
  (Equiv.piCongrRight (fun _ : J => Additive.toMul)).trans
    ((schemeTorusPoints O O J).trans ((baseIso O).homCongr (Iso.refl _)).symm)

theorem unitSections_left (z : J → Additive Oˣ) :
    (unitSections O J z).left = Spec.map (CommRingCat.ofHom
      (torusPoint (K := O) (fun s => (z s).toMul)).toRingHom) := by
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [Category.id_comp,Category.comp_id]
  rfl

end Q484.Height.IntegralTorus
