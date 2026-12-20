import Q484.CrystalFull.TransportPowerKillResidueCoeff
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull
variable {K F : Type*} [NormedField K] [IsUltrametricDist K] [Field F] (ι : F →+* K)
noncomputable section

def transportFractionRing : Subring F := (traceTransportBall K).comap ι

def transportFractionInclusion : transportFractionRing ι →+* traceTransportBall K :=
  (ι.comp (transportFractionRing ι).subtype).codRestrict (traceTransportBall K)
    (fun x => x.property)

theorem transport_fraction_injective : Function.Injective (transportFractionInclusion ι) :=
  fun _ _ h => Subtype.ext (ι.injective (congrArg Subtype.val h))

instance transportFractionLocalHom : IsLocalHom (transportFractionInclusion ι) := by
  constructor
  intro x hx
  have h : ‖ι x.val‖ = 1 := (jetModelBall_isUnit_iff _).mp hx
  have hn : x.val ≠ 0 := by intro e; rw [e,map_zero,norm_zero] at h; exact zero_ne_one h
  refine isUnit_iff_exists_inv.mpr ⟨⟨x.val⁻¹,?_⟩,Subtype.ext (mul_inv_cancel₀ hn)⟩
  change ‖ι x.val⁻¹‖ ≤ 1
  rw [map_inv₀,norm_inv,h,inv_one]

instance transportFractionLocal : IsLocalRing (transportFractionRing ι) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  have h := IsLocalRing.isUnit_or_isUnit_one_sub_self (transportFractionInclusion ι x)
  rw [← map_one (transportFractionInclusion ι),← map_sub] at h
  exact h.imp (isUnit_of_map_unit (transportFractionInclusion ι) _) (isUnit_of_map_unit (transportFractionInclusion ι) _)

def transportFractionResidue := ResidueField.map (transportFractionInclusion ι)

theorem transport_fraction_residue_injective : Function.Injective (transportFractionResidue ι) :=
  (transportFractionResidue ι).injective

theorem transport_fraction_residue_commutes (x : transportFractionRing ι) :
    transportFractionResidue ι (residue _ x) = residue _ (transportFractionInclusion ι x) :=
  ResidueField.map_residue _ _

theorem transport_fraction_residue_norm {σ : Type*} {P Q : MvPolynomial σ (transportFractionRing ι)}
    (h : MvPolynomial.map (residue _) P = MvPolynomial.map (residue _) Q) (j : σ →₀ ℕ) :
    ‖ι (P.coeff j).val - ι (Q.coeff j).val‖ < 1 := by
  have e := congrArg (fun T : MvPolynomial σ (ResidueField (transportFractionRing ι)) => T.coeff j) h
  simp only [MvPolynomial.coeff_map] at e
  have eq := congrArg (transportFractionResidue ι) e
  rw [transport_fraction_residue_commutes,transport_fraction_residue_commutes] at eq
  exact (jetModelBall_residue_eq_iff _ _).mp eq

end
end Q484.Crystal
