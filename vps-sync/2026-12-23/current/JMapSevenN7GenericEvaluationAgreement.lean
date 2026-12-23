import JMapSevenN7GenericSchemeSquare

open Q484.Main Q484.Geometry
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000

/-- The same lift works for every compatible change of generic coordinates. -/
def N7EvaluationAgreement {O M L I R T : Type} [CommRing O] [Field M] [Field L]
    [Algebra O M] [Algebra M L] [CommRing R] [CommRing T]
    (mk : MvPolynomial I O →+* R) (loc : R →+* T) (F : R →+* L) (a : I → L) : Prop :=
  ∃! g : T →+* L, g.comp loc = F ∧
    (∀ h : T →+* L, h.comp loc = F → h = g) ∧
    ∀ (S : Type) [CommRing S] [Algebra M S] (y : I → S)
      (θ : T ≃+* S), (∀ q : MvPolynomial I O, θ (loc (mk q)) =
        MvPolynomial.aeval (R := M) y (MvPolynomial.map (algebraMap O M) q)) →
      ∀ ψ : S →ₐ[M] L, (∀ i : I, ψ (y i) = a i) →
        g = ψ.toRingHom.comp θ.toRingHom

private theorem n7EvaluationOnGenerators {O M L I R T S : Type}
    [CommRing O] [Field M] [Field L] [Algebra O M] [Algebra M L]
    [CommRing R] [CommRing T] [CommRing S] [Algebra M S]
    (mk : MvPolynomial I O →+* R) (surj : Function.Surjective mk)
    (loc : R →+* T) (F : R →+* L) (a : I → L)
    (hc : ∀ b : O, F (mk (MvPolynomial.C b)) = algebraMap M L (algebraMap O M b))
    (hx : ∀ i : I, F (mk (MvPolynomial.X i)) = a i)
    (y : I → S) (θ : T ≃+* S)
    (hθ : ∀ q : MvPolynomial I O, θ (loc (mk q)) =
        MvPolynomial.aeval (R := M) y (MvPolynomial.map (algebraMap O M) q))
    (ψ : S →ₐ[M] L) (hψ : ∀ i : I, ψ (y i) = a i) :
    (ψ.toRingHom.comp θ.toRingHom).comp loc = F := by
  let H := (ψ.toRingHom.comp θ.toRingHom).comp loc
  have eq : H.comp mk = F.comp mk := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change ψ (θ (loc (mk (MvPolynomial.C b)))) = F (mk (MvPolynomial.C b))
      rw [hθ,MvPolynomial.map_C,MvPolynomial.aeval_C,ψ.commutes,hc]
    · intro i
      change ψ (θ (loc (mk (MvPolynomial.X i)))) = F (mk (MvPolynomial.X i))
      rw [hθ,MvPolynomial.map_X,MvPolynomial.aeval_X,hψ,hx]
  apply RingHom.ext
  intro r
  obtain ⟨q,rfl⟩ := surj r
  exact DFunLike.congr_fun eq q

private theorem n7EvaluationAtLocalization {O M L I R T : Type}
    [CommRing O] [Field M] [Field L] [Algebra O M] [Algebra M L]
    [CommRing R] [CommRing T] [Algebra R T]
    (mk : MvPolynomial I O →+* R) (surj : Function.Surjective mk)
    (t : R) [IsLocalization.Away t T] (F : R →+* L) (a : I → L)
    (hu : IsUnit (F t))
    (hc : ∀ b : O, F (mk (MvPolynomial.C b)) = algebraMap M L (algebraMap O M b))
    (hx : ∀ i : I, F (mk (MvPolynomial.X i)) = a i) :
    N7EvaluationAgreement (M := M) mk (algebraMap R T) F a := by
  let g : T →+* L := IsLocalization.Away.lift t hu
  have hg : g.comp (algebraMap R T) = F := IsLocalization.Away.lift_comp t hu
  have unique (h : T →+* L) (hh : h.comp (algebraMap R T) = F) : h = g :=
    IsLocalization.ringHom_ext (Submonoid.powers t) (hh.trans hg.symm)
  unfold N7EvaluationAgreement
  refine ⟨g,⟨hg,unique,?_⟩,fun h hh => unique h hh.1⟩
  intro S _ _ y θ hθ ψ hψ
  exact (unique _ (n7EvaluationOnGenerators (M := M) mk surj
    (algebraMap R T) F a hc hx y θ hθ ψ hψ)).symm

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7GenericEvaluationAgreement
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    (π : n7_integer_ring M) (hirr : Irreducible π)
    {I : Type} (C : Ideal (MvPolynomial I (n7_integer_ring M)))
    (a : I → valuationSubring p L)
    (G : (MvPolynomial I (n7_integer_ring M) ⧸ C) →+* valuationSubring p L)
    (hG : G.comp (Ideal.Quotient.mk C) = n7_chart_map (n7_integer_map M) a) :
    let O := n7_integer_ring M
    let R := MvPolynomial I O ⧸ C
    let mk := Ideal.Quotient.mk C
    let t := mk (MvPolynomial.C π)
    let T := Localization.Away t
    let loc := algebraMap R T
    let F := (valuationSubring p L).subtype.comp G
    N7EvaluationAgreement (O := ↥O) (M := ↥M) (R := R) (T := T) (L := L) (I := I)
      mk loc F (fun i => (a i : L)) := by
  intro O R mk t T loc F
  let c := (valuationSubring p L).subtype.comp (n7_integer_map M)
  have hc (b : O) : F (mk (MvPolynomial.C b)) = c b := by
    change (valuationSubring p L).subtype
      ((G.comp (Ideal.Quotient.mk C)) (MvPolynomial.C b)) = _
    rw [hG]
    simp [n7_chart_map,c]
  have hx (i : I) : F (mk (MvPolynomial.X i)) = (a i : L) := by
    change (valuationSubring p L).subtype
      ((G.comp (Ideal.Quotient.mk C)) (MvPolynomial.X i)) = _
    rw [hG]
    simp [n7_chart_map]
  have inj : Function.Injective c := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hu : IsUnit (F t) := by
    rw [show F t = c π from hc π]
    exact isUnit_iff_ne_zero.mpr (fun h => hirr.ne_zero (inj (h.trans (map_zero c).symm)))
  refine n7EvaluationAtLocalization (O := ↥O) (M := ↥M) (R := R)
    (T := T) (I := I) (L := L) mk (Ideal.Quotient.mk_surjective (I := C))
    t F (fun i => (a i : L)) hu ?_ hx
  intro b
  exact hc b

#print axioms n7GenericEvaluationAgreement
end
end Q484.PackSeven
