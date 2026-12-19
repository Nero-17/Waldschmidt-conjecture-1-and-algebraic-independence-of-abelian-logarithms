import Q484.Crystal.ExceptionNeroSpecialN7JointExtend

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
universe u v
variable {M : Type u} [Category.{v} M]
    {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
    {k : Type} [Field k]
    {E V : Type} [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7LiftRead23
    (red : M ⥤ Over (Spec (.of L))) {S T : M} (f : S ⟶ T)
    {X Y : Over (Spec (.of L))} [GrpObj Y]
    (m : red.obj S ≅ X) (phi : X ≅ Y) (n : red.obj T ≅ Y)
    (W : WeierstrassCurve.Affine L) [W.IsElliptic]
    (pt : (U ⟶ Y) ≃* Multiplicative W.Point)
    (ζ j : traceEndRing W) (l : Fin 4)
    {A B G H : Type} (r : A → G) (s : B → H) (q : A → B)
    (src : G → W.Point) (dst : H → W.Point)
    (sur : Function.Surjective r)
    (point : (U ⟶ red.obj S) → G)
    (mark : ∀ P, (pt (P ≫ (m.trans phi).hom)).toAdd = src (point P))
    (reduce : ∀ P z, r z = point P →
      (pt (P ≫ red.map f ≫ n.hom)).toAdd = dst (s (q z)))
    (velu : ∀ z, dst (s (q z)) = (firstQuotientArrow (2*ζ+1) j l).val (src (r z))) :
    ∀ P : U ⟶ red.obj S, (pt (P ≫ red.map f ≫ n.hom)).toAdd =
      (firstQuotientArrow (2*ζ+1) j l).val (pt (P ≫ (m.trans phi).hom)).toAdd := by
  intro P
  obtain ⟨z,hz⟩ := sur (point P)
  rw [reduce P z hz, velu z, hz, mark P]

theorem specialN7PullRead23
    (dr : Mᵒᵖ ⥤ ModuleCat.{0} k) {S T : M} (f : S ⟶ T)
    (sa : dr.obj (Opposite.op S) ≃ₗ[k] V)
    (ta : dr.obj (Opposite.op T) ≃ₗ[k] E)
    (q : E →ₗ[k] V) (b : Module.Basis (Fin 2) k E)
    {A : Type*} [AddCommGroup A] [Module k A] (cl : A →ₗ[k] V) (a x : A)
    (h₀ : q (b 0) = cl a) (h₁ : q (b 1) = cl x)
    (p₀ : sa ((dr.map f.op).hom (ta.symm (b 0))) = cl a)
    (p₁ : sa ((dr.map f.op).hom (ta.symm (b 1))) = cl x) :
    q = sa.toLinearMap.comp ((dr.map f.op).hom.comp ta.symm.toLinearMap) := by
  apply b.ext
  intro i
  fin_cases i
  · exact h₀.trans p₀.symm
  · exact h₁.trans p₁.symm

#print axioms specialN7LiftRead23
#print axioms specialN7PullRead23
end Q484.Crystal.NeroFirstCopy
