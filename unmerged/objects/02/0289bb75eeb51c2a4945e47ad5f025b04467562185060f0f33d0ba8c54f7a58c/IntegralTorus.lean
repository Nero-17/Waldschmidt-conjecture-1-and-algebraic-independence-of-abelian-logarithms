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
variable (O J : Type) [CommRing O]

noncomputable abbrev schemeTorus : Over (Spec (.of O)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O (torusRing O J))))

noncomputable def integralSection (φ : torusRing O J →ₐ[O] O) :
    Over.mk (𝟙 (Spec (.of O))) ⟶ schemeTorus O J :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap O (torusRing O J))) = 𝟙 _
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap O (torusRing O J)) ≫
        CommRingCat.ofHom φ.toRingHom = 𝟙 (CommRingCat.of O) :=
      CommRingCat.hom_ext (RingHom.ext φ.commutes)
    rw [h,Spec.map_id])

set_option backward.isDefEq.respectTransparency false in
theorem integralSection_bijective : Function.Bijective (integralSection O J) := by
  constructor
  · intro φ ψ he
    have h : Spec.map (CommRingCat.ofHom φ.toRingHom) =
        Spec.map (CommRingCat.ofHom ψ.toRingHom) :=
      congrArg (fun p : Over.mk (𝟙 (Spec (.of O))) ⟶ schemeTorus O J => p.left) he
    exact AlgHom.ext fun a => ConcreteCategory.congr_hom (Spec.map_injective h) a
  · intro p
    let f := Spec.preimage p.left
    have hf : Spec.map f = p.left := Spec.map_preimage _
    have hw := Over.w p
    change p.left ≫ Spec.map (CommRingCat.ofHom (algebraMap O (torusRing O J))) = 𝟙 _ at hw
    rw [← hf, ← Spec.map_comp] at hw
    have hmap : CommRingCat.ofHom (algebraMap O (torusRing O J)) ≫ f = 𝟙 (CommRingCat.of O) := Spec.map_injective (hw.trans (Spec.map_id (CommRingCat.of O)).symm)
    let φ : torusRing O J →ₐ[O] O :=
      { f.hom with commutes' := fun a => ConcreteCategory.congr_hom hmap a }
    exact ⟨φ,Over.OverMorphism.ext hf⟩

noncomputable def unitSections :
    (J → Additive Oˣ) ≃ (Over.mk (𝟙 (Spec (.of O))) ⟶ schemeTorus O J) :=
  (Equiv.piCongrRight (fun _ : J => Additive.toMul)).trans
    ((torusRepresentable (K := O) (ι := J) (L := O)).trans
      (Equiv.ofBijective _ (integralSection_bijective O J)))

end Q484.Height.IntegralTorus


