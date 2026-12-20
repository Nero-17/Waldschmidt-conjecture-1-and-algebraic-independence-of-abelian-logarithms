import Q484.HeightFull.VectorCubicClassical
import Q484.Local.SectionTangent
import Q484.Geometry.AffineEval
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm sectionAlgebra
set_option maxHeartbeats 900000
variable {K : Type} [Field K]

theorem vectorCubicLieUpper (A : Over (Spec (.of K))) (e : fieldSource K ⟶ A)
    (U : A.left.Opens) (hU : IsAffineOpen U) (he : pointSupport A e ∈ U)
    (s w h : Γ(A.left,U)) (gen : Algebra.adjoin K ({s,w} : Set Γ(A.left,U)) = ⊤)
    (eq : w*h = s^3)
    (zero : Lie.augmentation A e (A.left.presheaf.germ U (pointSupport A e) he w) = 0)
    (one : Lie.augmentation A e (A.left.presheaf.germ U (pointSupport A e) he h) = 1) :
    Module.finrank K (lieSpace A e) ≤ 1 := by
  let x : U := ⟨pointSupport A e,he⟩
  letI : Algebra Γ(A.left,U) (Lie.localRing A e) :=
    TopCat.Presheaf.algebra_section_stalk A.left.presheaf x
  let M := (hU.primeIdealOf x).asIdeal.primeCompl
  letI : IsLocalization M (Lie.localRing A e) := hU.isLocalization_stalk x
  let g : Γ(A.left,U) →ₐ[K] Lie.localRing A e :=
    { (algebraMap Γ(A.left,U) (Lie.localRing A e)) with
      commutes' := by
        intro a
        have hh : A.hom.appLE ⊤ U (by simp) ≫ A.left.presheaf.germ U (pointSupport A e) he =
            A.hom.appTop ≫ A.left.presheaf.germ ⊤ (pointSupport A e) trivial := by
          simp only [Scheme.Hom.appLE,Category.assoc,TopCat.Presheaf.germ_res]
          rfl
        exact congrArg (fun u : Γ(Spec (.of K), ⊤) ⟶ Lie.localRing A e =>
          u ((Scheme.ΓSpecIso (.of K)).inv a)) hh }
  change Lie.augmentation A e (g w) = 0 at zero
  change Lie.augmentation A e (g h) = 1 at one
  let ev : lieSpace A e →ₗ[K] K :=
    { toFun := fun D => Lie.eval A e D (g s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective ev := by
    intro D E heq
    change Derivation K (Lie.localRing A e) K at D E
    change D (g s) = E (g s) at heq
    have hw : D (g w) = E (g w) := by
      have hg := congrArg g eq
      rw [map_mul,map_pow] at hg
      have ha : g s ^ 3 ∈ Algebra.adjoin K ({g s} : Set (Lie.localRing A e)) :=
        pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _
      have hd := Derivation.eqOn_adjoin (show Set.EqOn D E {g s} by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy,heq]) ha
      rw [← hg,D.leibniz,E.leibniz] at hd
      change Lie.augmentation A e (g w) * _ + Lie.augmentation A e (g h) * _ =
        Lie.augmentation A e (g w) * _ + Lie.augmentation A e (g h) * _ at hd
      simpa only [zero,one,zero_mul,one_mul,zero_add] using hd
    have same (r : Γ(A.left,U)) : D (g r) = E (g r) := by
      have hm : r ∈ Algebra.adjoin K ({s,w} : Set Γ(A.left,U)) := by rw [gen]; trivial
      apply Derivation.eqOn_adjoin (s := g '' ({s,w} : Set Γ(A.left,U)))
      · rintro _ ⟨a,ha,rfl⟩
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
        rcases ha with rfl|rfl
        · exact heq
        · exact hw
      · rw [← AlgHom.map_adjoin]
        exact ⟨r,hm,rfl⟩
    apply Derivation.ext
    intro y
    obtain ⟨⟨r,m⟩,hr⟩ := IsLocalization.surj M y
    change y * g m = g r at hr
    have hd := same r
    rw [← hr,D.leibniz,E.leibniz,same m] at hd
    obtain ⟨v,hv⟩ := IsLocalization.map_units (Lie.localRing A e) m
    change (v : Lie.localRing A e) = g m at hv
    rw [← hv] at hd
    simpa only [← mul_smul,Units.inv_mul,one_smul] using
      congrArg (fun z : K => (↑(v⁻¹) : Lie.localRing A e) • z) (add_left_cancel hd)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

#print axioms vectorCubicLieUpper
end Q484.HeightFull
