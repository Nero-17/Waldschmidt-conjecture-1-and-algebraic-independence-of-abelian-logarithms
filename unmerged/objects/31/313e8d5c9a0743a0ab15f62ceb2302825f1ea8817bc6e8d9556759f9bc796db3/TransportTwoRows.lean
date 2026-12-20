import Q484.CrystalFull.TransportLiftDisk
namespace Q484.Crystal
open KaehlerDifferential
variable {F K : Type*} [Field F] [CharZero F] [Field K]
set_option maxHeartbeats 2100000

theorem transport_generic_two_rows (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (G : Module.End F (transportH1 E)) (act : transportCohomRealizes E E u G)
    (X : Matrix (Fin 2) (Fin 2) F)
    (row : ∀ i, transportGenericPull E.toAffine E.toAffine u
      (if i = (0 : Fin 2) then (1,0) else (0,1)) (X i 0, X i 1)) :
    X = transportCohomMatrix E E G := by
  have l := transport_generic_pull_unique E.toAffine E.toAffine u (row 0) (act (1,0))
  have r := transport_generic_pull_unique E.toAffine E.toAffine u (row 1) (act (0,1))
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst l
  · exact congrArg Prod.snd l
  · exact congrArg Prod.fst r
  · exact congrArg Prod.snd r

theorem transport_integral_two_rows {R : Type*} [CommRing R] (ι : R →+* F)
    (E : WeierstrassCurve F) [E.IsElliptic]
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (G : Module.End F (transportH1 E)) (act : transportCohomRealizes E E u G)
    (X : Matrix (Fin 2) (Fin 2) R)
    (row : ∀ i, ∃ z, pdPull u (transportGenericForm E.toAffine
      (if i = (0 : Fin 2) then (1,0) else (0,1))) -
      transportGenericForm E.toAffine (ι (X i 0),ι (X i 1)) = D F E.toAffine.FunctionField z)
    (j : F →+* K) :
    X.map (j.comp ι) = (transportCohomMatrix E E G).map j := by
  have eq := transport_generic_two_rows E u G act (X.map ι) row
  rw [← eq]
  rfl
#print axioms transport_integral_two_rows
end Q484.Crystal
