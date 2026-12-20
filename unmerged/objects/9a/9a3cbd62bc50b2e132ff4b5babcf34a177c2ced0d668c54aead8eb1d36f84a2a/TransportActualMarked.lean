import Q484.CrystalFull.TransportActualConjugate
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {R K O T F : Type*} [CommRing R] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing O] [IsLocalRing O] [CommRing T]
    [Field F] [DecidableEq F] [IsAlgClosed F] [CharZero F] [Infinite F] [Algebra O F]
set_option maxHeartbeats 2000000


theorem transport_actual_conjugate_to (D Y : WeierstrassCurve F) [D.IsElliptic] [Y.IsElliptic]
    (w : VariableChange F) (hw : w • D = Y)
    (a : AddMonoid.End D.toAffine.Point) (T₀ : Bool × Bool → MvPolynomial Bool F)
    (ga : represents D T₀ a) (Q : Matrix (Fin 2) (Fin 2) F) (ha : LiftShortAction D a Q) :
    ∃ (e : D.toAffine.Point ≃+ Y.toAffine.Point)
      (b : AddMonoid.End Y.toAffine.Point) (U : Bool × Bool → MvPolynomial Bool F)
      (P : Matrix (Fin 2) (Fin 2) F),
      (∀ x : D.toAffine.Point, x ≠ 0 →
        affineCoords Y.toAffine (e x) false = traceChangeX w (affineCoords D.toAffine x false) ∧
        affineCoords Y.toAffine (e x) true = traceChangeY w (affineCoords D.toAffine x false)
          (affineCoords D.toAffine x true)) ∧
      (∀ x, e (a x) = b (e x)) ∧ represents Y U b ∧ LiftShortAction Y b P ∧
      P * !![(w.u:F),0;0,(↑w.u⁻¹:F)] = !![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q := by
  subst Y
  obtain ⟨e,b,U,P,hx,h⟩ := transport_actual_conjugate D w a T₀ ga Q ha
  refine ⟨e,b,U,P,?_,h⟩
  intro x hn
  rw [hx]
  cases x with
  | zero => exact (hn rfl).elim
  | some x y h => exact ⟨rfl,rfl⟩

theorem transport_actual_marked (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (L : WeierstrassCurve R) (α : O →+* traceTransportBall K) [IsLocalHom α]
    (j : T →+* O) (V : WeierstrassCurve T) [V.IsElliptic]
    (v : VariableChange T) (Y₀ Y : WeierstrassCurve (ResidueField O))
    (hd : (V.map j).map (residue O) = Y₀) (h : v.map ((residue O).comp j) • Y₀ = Y)
    (hy : Y.map (ResidueField.map α) =
      L.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf))) :
    let A := V.map j
    let A' := v.map j • A
    let D := A.map (algebraMap O F)
    let D' := A'.map (algebraMap O F)
    let w := v.map ((algebraMap O F).comp j)
    ∀ (a : AddMonoid.End D.toAffine.Point) (T₀ : Bool × Bool → MvPolynomial Bool F),
      represents D T₀ a → ∀ Q, LiftShortAction D a Q →
    ∃ s : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1},
      A'.map α = (jetModelUniversal L).map (traceIntegralEval f hf s.val s.property) ∧
      (∀ i, s.val i = (traceTransportBall K).subtype (jetModelCoeffs (A'.map α) i) -
        f (jetModelCoeffs L i)) ∧
      w • D = D' ∧
      ∃ (e : D.toAffine.Point ≃+ D'.toAffine.Point)
        (b : AddMonoid.End D'.toAffine.Point) (U : Bool × Bool → MvPolynomial Bool F)
        (P : Matrix (Fin 2) (Fin 2) F),
        (∀ x : D.toAffine.Point, x ≠ 0 →
          affineCoords D'.toAffine (e x) false = traceChangeX w (affineCoords D.toAffine x false) ∧
          affineCoords D'.toAffine (e x) true = traceChangeY w (affineCoords D.toAffine x false)
            (affineCoords D.toAffine x true)) ∧
        (∀ x, e (a x) = b (e x)) ∧ represents D' U b ∧ LiftShortAction D' b P ∧
        P * !![(w.u:F),0;0,(↑w.u⁻¹:F)] = !![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q := by
  intro A A' D D' w a T₀ ga Q ha
  obtain ⟨s,hs,hc,hw,_⟩ := transport_actual_endpoint (F:=F) f hf L α j V v Y₀ Y hd h hy
  exact ⟨s,hs,hc,hw,transport_actual_conjugate_to D D' w hw a T₀ ga Q ha⟩
#print axioms transport_actual_marked
end Q484.Crystal
