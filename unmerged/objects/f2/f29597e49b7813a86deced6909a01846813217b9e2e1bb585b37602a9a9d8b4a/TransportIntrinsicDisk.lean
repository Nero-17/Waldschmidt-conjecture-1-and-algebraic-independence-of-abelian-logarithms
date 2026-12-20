import Q484.CrystalFull.TransportLineIntrinsic
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
local notation "Ball" => traceTransportBall K

theorem transportIntrinsicDisk (H : WeierstrassCurve Ball) [H.IsElliptic] (d : Fin 5 → Ball)
    (all : ∀ (Z : WeierstrassCurve Ball) [Z.IsElliptic], Z.map (residue _) = H.map (residue _) →
      ∃ T, TransportLineIntrinsic H Z T) :
    let i := (traceTransportBall K).subtype
    let J := jetModelFive (i ∘ jetModelCoeffs H) (i ∘ d)
    ∀ u : K, ‖u‖ < 1 → ∃ T, TransportLineEndpoint
      (J.c₄ * Polynomial.C (12 : K)⁻¹) (J.c₆ * Polynomial.C (216 : K)⁻¹) u T := by
  intro i J u hu
  let v : Ball := ⟨u, hu.le⟩
  let c := fun j => jetModelCoeffs H j + v*d j
  let Z : WeierstrassCurve Ball := ⟨c 0,c 1,c 2,c 3,c 4⟩
  have diff (j : Fin 5) : jetModelCoeffs Z j = jetModelCoeffs H j + v*d j := by
    fin_cases j <;> rfl
  have hv : residue Ball v = 0 := by
    rw [← map_zero (residue Ball)]
    apply (jetModelBall_residue_eq_iff v 0).mpr
    simpa using hu
  have e (j : Fin 5) : residue Ball (c j) = residue Ball (jetModelCoeffs H j) := by
    simp [c,hv]
  have same : Z.map (residue _) = H.map (residue _) := by
    ext1
    · exact e 0
    · exact e 1
    · exact e 2
    · exact e 3
    · exact e 4
  haveI : Z.IsElliptic := by
    constructor
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [← WeierstrassCurve.map_Δ,same,WeierstrassCurve.map_Δ]
    exact (residue_ne_zero_iff_isUnit _).mpr (WeierstrassCurve.IsElliptic.isUnit _)
  obtain ⟨T,hT⟩ := all Z same
  exact ⟨T,hT v d hu diff⟩
#print axioms transportIntrinsicDisk
end Q484.CrystalFull
