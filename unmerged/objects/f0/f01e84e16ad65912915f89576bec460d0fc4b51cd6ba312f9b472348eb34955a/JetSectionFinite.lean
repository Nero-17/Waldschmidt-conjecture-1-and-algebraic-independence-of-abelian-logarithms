import Q484.CrystalFull.JetSectionMarked
import Q484.CrystalFull.JetSectionLabel

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve

variable {Ω k : Type} [Field Ω] [CharZero Ω] [Field k] [DecidableEq Ω] [DecidableEq k]
    {N : ℕ} (D : WeierstrassCurve k) (E : WeierstrassCurve Ω)
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)

noncomputable def jetSectionTorsion : killedBy N D.toAffine.Point →+ E.toAffine.Point :=
  (killedBy N E.toAffine.Point).subtype.comp e.symm.toAddMonoidHom

theorem jetSectionTorsion_injective : Function.Injective (jetSectionTorsion D E e) :=
  fun _ _ h => e.symm.injective (Subtype.ext h)

theorem jetSectionTorsion_sep (U V : killedBy N D.toAffine.Point)
    (hu : U ≠ 0) (hv : V ≠ 0) (hne : U ≠ V) (hn : U ≠ -V) :
    affineCoords D.toAffine U.val false ≠ affineCoords D.toAffine V.val false := by
  exact (trace_slope_coordinate D.toAffine V.val U.val
    (fun h => hv (Subtype.ext h)) (fun h => hu (Subtype.ext h))
    (fun h => hne (Subtype.ext h)) (fun h => hn (Subtype.ext h))).symm

variable (r : E.toAffine.Point →+ D.toAffine.Point) (he : ∀ P, (e P).val = r P.val)
    (b : D.toAffine.Point → Ω)

include he in
theorem jetSection_source_rep
    (src : ∀ T U, N • T = 0 → N • U = 0 → T ≠ 0 → U ≠ 0 →
      affineCoords D.toAffine T false ≠ affineCoords D.toAffine U false →
      ∀ P Q, N • P = 0 → N • Q = 0 → r P = T → r Q = U →
      TraceSlopeRep E.toAffine (affineCoords E.toAffine P false) (affineCoords E.toAffine P true)
        (affineCoords E.toAffine Q false) (affineCoords E.toAffine Q true)
        (b T-E.a₁/2) (b U-E.a₁/2) (b (T+U)-E.a₁/2)) :
    JetSectionRep E.toAffine (jetSectionTorsion D E e) (fun U => b U.val) := by
  intro U V hu hv hne hn
  have red (P : killedBy N D.toAffine.Point) : r (e.symm P).val = P.val :=
    (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply P))
  exact src U.val V.val U.property V.property (fun h => hu (Subtype.ext h))
    (fun h => hv (Subtype.ext h)) (jetSectionTorsion_sep D U V hu hv hne hn)
    _ _ (e.symm U).property (e.symm V).property (red U) (red V)

include he in
theorem jetSection_target_rep
    (s : D.toAffine.Point → E.toAffine.Point)
    (label : ∀ T, N • T = 0 → T ≠ 0 → N • s T = 0 ∧ r (s T) = T)
    (dst : ∀ T U, N • T = 0 → N • U = 0 → T ≠ 0 → U ≠ 0 →
      affineCoords D.toAffine T false ≠ affineCoords D.toAffine U false →
      TraceSlopeRep E.toAffine (affineCoords E.toAffine (s T) false)
        (affineCoords E.toAffine (s T) true) (affineCoords E.toAffine (s U) false)
        (affineCoords E.toAffine (s U) true) (b T-E.a₁/2) (b U-E.a₁/2) (b (T+U)-E.a₁/2)) :
    JetSectionRep E.toAffine (jetSectionTorsion D E e) (fun U => b U.val) := by
  intro U V hu hv hne hn
  have eq (P : killedBy N D.toAffine.Point) (hp : P ≠ 0) :
      jetSectionTorsion D E e P = s P.val := by
    obtain ⟨ht,hr⟩ := label P.val P.property (fun h => hp (Subtype.ext h))
    exact jetSection_injective r e he _ _ (e.symm P).property ht
      ((he _).symm.trans ((congrArg Subtype.val (e.apply_symm_apply P)).trans hr.symm))
  rw [eq U hu,eq V hv]
  exact dst U.val V.val U.property V.property (fun h => hu (Subtype.ext h))
    (fun h => hv (Subtype.ext h)) (jetSectionTorsion_sep D U V hu hv hne hn)

variable {G : Type*} [AddCommGroup G]

theorem jetSection_auxiliary {n m : ℕ} (hm : 1 < m)
    (card : Nat.card {P : G // m • P = 0} = m^2) (T : G) (ht : n • T = 0) (nt : T ≠ 0) :
    ∃ U V : killedBy (n*m) G, U.val = T ∧ n • U = 0 ∧ m • V = 0 ∧ U ≠ 0 ∧ V ≠ 0 := by
  have h : 1 < Nat.card {P : G // m • P = 0} := by rw [card]; nlinarith
  haveI : Finite {P : G // m • P = 0} := Nat.finite_of_card_ne_zero (by omega)
  letI := Fintype.ofFinite {P : G // m • P = 0}
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨S,hs⟩ := Fintype.exists_ne_of_one_lt_card h ⟨0,smul_zero _⟩
  have hn : (n*m) • T = 0 := by rw [mul_nsmul,ht,smul_zero]
  have hv : (n*m) • S.val = 0 := by rw [Nat.mul_comm,mul_nsmul,S.property,smul_zero]
  exact ⟨⟨T,hn⟩,⟨S.val,hv⟩,rfl,Subtype.ext ht,Subtype.ext S.property,
    fun e => nt (congrArg Subtype.val e),
    fun e => hs (Subtype.ext (congrArg (fun z : killedBy (n*m) G => z.val) e))⟩

end Q484.CrystalFull
