import Q484.HeightFull.TwistMarkedPlaces
import Q484.HeightFull.PrescribedTransfer
import Q484.Height.ColumnLinear

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division NumberField IsDedekindDomain

variable {I : Type} [LinearOrder I] {E A : Type} [AddCommGroup E] [AddCommGroup A]

theorem columnBasis_recenter (N : ℕ) [NeZero N] (P Q₀ Q : E)
    (h₀ : N • Q₀ = P) (h : N • Q = P) (b : killedBy N E ≃+ TorsionCoords I N)
    (x : MarkedDivision N P) :
    let d : killedBy N E := ⟨Q-Q₀, by change N • (Q-Q₀) = 0; rw [smul_sub,h,h₀,sub_self]⟩
    let y := columnBasis N P Q₀ h₀ b x
    columnBasis N P Q h b x = (y.1,y.2 - y.1 • b d) := by
  intro d
  refine Quotient.inductionOn x ?_
  intro a
  change ((a.1 : ZMod N),b (markedRepCoordinates N P Q h a).2) =
    ((a.1 : ZMod N),b (markedRepCoordinates N P Q₀ h₀ a).2 - (a.1 : ZMod N) • b d)
  rw [Int.cast_smul_eq_zsmul,← map_zsmul,← map_sub]
  refine Prod.ext rfl ?_
  apply congrArg b
  apply Subtype.ext
  change a.2.val - a.1 • Q = a.2.val - a.1 • Q₀ - a.1 • (Q-Q₀)
  rw [smul_sub]
  abel

theorem columnBasis_base_change (N : ℕ) [NeZero N] (j : E →+ A)
    (P Q : E) (hQ : N • Q = P) (q : A) (eq : j Q = q)
    (b : killedBy N E ≃+ TorsionCoords I N) (bL : killedBy N A ≃+ TorsionCoords I N)
    (hb : ∀ z, bL (torsionProjection N j z) = b z) (x : MarkedDivision N P) :
    columnBasis N (j P) q (by rw [← eq, ← map_nsmul,hQ]) bL (markedBaseChange N j P x) =
      columnBasis N P Q hQ b x := by
  subst q
  refine Quotient.inductionOn x ?_
  intro a
  apply Prod.ext
  · rfl
  · change bL _ = b (markedRepCoordinates N P Q hQ a).2
    rw [← hb]
    apply congrArg bL
    apply Subtype.ext
    change j a.2.val - a.1 • j Q = j (a.2.val - a.1 • Q)
    rw [map_sub,map_zsmul]

variable {K M L C : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Field L] [NormedField C] [IsUltrametricDist C]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
local notation "GM" => schemePoints G (Over.mk (fieldSpecMap K M))
local notation "GL" => schemePoints G (Over.mk (fieldSpecMap K L))

set_option maxHeartbeats 2000000 in
theorem twist_receiving_labels (embL : L →+* C)
    (receive : (L →+* C) → Prop)
    (places : ∃ σ : ↥(primesOverFinset (markedPlace (embL.comp (algebraMap K L))) (𝓞 M)) → L →+* C,
      (∀ v (a : K), σ v (algebraMap K L a) = embL (algebraMap K L a)) ∧
      (∀ v, markedPlace ((σ v).comp (algebraMap M L)) = v.val) ∧ ∀ v, receive (σ v))
    (N : ℕ) [NeZero N] (onto : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (Q₀ : GM) (h₀ : N • Q₀ = restrictPoints G (fieldPointArrow K M) R)
    (q : GL) (hq : N • q = restrictPoints G (fieldPointArrow K L) R)
    (b : killedBy N GM ≃+ TorsionCoords I N) :
    let j := towerPoints K M L G
    let P := restrictPoints G (fieldPointArrow K M) R
    ∃ (σ : ↥(primesOverFinset (markedPlace (embL.comp (algebraMap K L))) (𝓞 M)) → L →+* C)
      (Q : GM) (hQ : N • Q = P) (e : j Q = q)
      (bL : killedBy N GL ≃+ TorsionCoords I N),
      (∀ v (a : K), σ v (algebraMap K L a) = embL (algebraMap K L a)) ∧
      (∀ v, markedPlace ((σ v).comp (algebraMap M L)) = v.val) ∧ (∀ v, receive (σ v)) ∧
      (∀ z, bL (torsionProjection N j z) = b z) ∧
      ∀ x : MarkedDivision N P,
      let d : killedBy N GM := ⟨Q-Q₀, by change N • (Q-Q₀) = 0; rw [smul_sub,hQ,h₀]; exact sub_self _⟩
      let y := columnBasis N P Q₀ h₀ b x
      columnBasis N (j P) q (by rw [← e,← map_nsmul,hQ]) bL (markedBaseChange N j P x) =
        (y.1,y.2 - y.1 • b d) := by
  intro j P
  obtain ⟨σ,hσ,hv,hr⟩ := places
  obtain ⟨Q,hQ,e⟩ := prescribed_tower_point G N onto R Q₀ h₀ q hq
  have bij : Function.Bijective (torsionProjection N j) :=
    ⟨fun _ _ h => Subtype.ext (towerPoints_injective K M L G (congrArg Subtype.val h)),onto⟩
  let a := AddEquiv.ofBijective _ bij
  let bL := a.symm.trans b
  have hb (z) : bL (torsionProjection N j z) = b z := congrArg b (a.symm_apply_apply z)
  refine ⟨σ,Q,hQ,e,bL,hσ,hv,hr,hb,fun x => ?_⟩
  exact (columnBasis_base_change N j P Q hQ q e b bL hb x).trans
    (columnBasis_recenter N P Q₀ Q h₀ hQ b x)

end Q484.Height
