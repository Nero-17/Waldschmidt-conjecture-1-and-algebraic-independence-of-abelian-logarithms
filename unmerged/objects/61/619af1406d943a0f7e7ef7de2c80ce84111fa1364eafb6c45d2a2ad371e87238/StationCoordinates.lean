import Q484.SingleCrystal.StationRatio
namespace Q484.JointCrystal
local notation "Pts" => BernardiRationalPoints
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout Q484.Signed Module
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
variable {G N : Type} [AddCommGroup G] [Module ℚ G] [AddCommGroup N] [Module K N]
local notation "J" => PairIndex I
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem SignedMarking.of_station_coordinates
    {s : Basis (Fin 2) K N} {v : N →ₗ[K] N}
    {Q : G →ₗ[ℚ] K} {R : G →ₗ[ℚ] G →ₗ[ℚ] K} {P : Basis I ℚ G}
    {M : Type} [AddCommGroup M] [Module K M]
    (r : Basis (Fin 2) K M) (e : M ≃ₗ[K] N) (f : M →ₗ[K] M)
    (a : ℤ) (p : ℕ) (hp : p.Prime)
    (comm : ∀ x, v (e x) = e (f x))
    (desc : ∀ i j, ∃ z : F, algebraMap F K z = LinearMap.toMatrix r r f i j)
    (ht : (LinearMap.toMatrix r r f).trace = (a : K))
    (hd₀ : (LinearMap.toMatrix r r f).det = (p : K))
    (cup : N →ₗ[K] N →ₗ[K] K) (alt : ∀ x, cup x x = 0)
    (hs₀ : cup (s 0) (s 1) = 1) (hr : cup (e (r 0)) (e (r 1)) = 1)
    (n : ℤ) (hn : n ≠ 0) (t : I → K) (d : ℕ) (hd : 0 < d)
    (W : WeierstrassCurve.Affine ℤ) (hs : ∀ x y, R x y = R y x)
    (lift : I → Pts W)
    (incl : Pts W →+ G)
    (rep : ∀ i, incl (lift i) = P i)
    (logUnit : Kˣ →* Multiplicative K)
    (sigma : Pts W → K)
    (correction : Pts W → K)
    (normalized : BernardiNormalized
    (bernardiHeight (bernardiUpperLog logUnit) bernardiX (fun x => sigma x * correction x))
    (fun x => R (incl x) (incl x)))
    (disc : AddSubgroup (Pts W))
    (quad : ∀ x y : disc,
    let b := bernardiHeight (bernardiUpperLog logUnit) bernardiX
      (fun z => sigma z * correction z)
    b ↑(x+y) + b ↑(x-y) = 2*b ↑x + 2*b ↑y)
    (small : ∀ i, d • lift i ∈ disc)
    (regular : ∀ x ∈ disc, x ≠ 0 →
    (Nat.sqrt (bernardiX x).den : K) ≠ 0 ∧ sigma x ≠ 0 ∧ correction x ≠ 0 ∧
    bernardiUpperLog logUnit (correction x) = (W.b₂ : K) * Q (incl x)^2 / 24)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hD : D.det = 1)
    (data : CurveStationWindow e₀ (scaledMarks (n : K)
      (fun i j => if j = 0 then Q (d • P i) else t i) (fun j : J =>
            let x := d • lift j.val.1
            let y := d • lift j.val.2
            let den := fun z : Pts W => (Nat.sqrt (bernardiX z).den : K)
            bernardiUpperLog logUnit
              (den (x+y)*sigma x*sigma y/(den x*den y*sigma (x+y))) + t j.val.1 * Q (incl y)))
      (LinearMap.toMatrix s r e.symm.toLinearMap) U (rawFrame U D m)) :
    SignedMarking F s v Q R P := by
  choose A₀ h₀ using desc
  let A : Matrix (Fin 2) (Fin 2) F := Matrix.of A₀
  have hA : ∀ i j, algebraMap F K (A i j) = LinearMap.toMatrix r r f i j := h₀
  have traceA : Matrix.trace A = (a : F) := by
    apply (algebraMap F K).injective
    rw [Matrix.trace_fin_two, map_add, hA, hA, map_intCast, ← Matrix.trace_fin_two, ht]
  have detA : Matrix.det A = (p : F) := by
    apply (algebraMap F K).injective
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, hA, hA, hA, hA, map_natCast,
      ← Matrix.det_fin_two, hd₀]
  have columns : ∀ j, f (r j) = ∑ i, algebraMap F K (A i j) • r i := by
    intro j
    simp only [hA, LinearMap.toMatrix_apply, Basis.sum_repr]
  exact SignedMarking.of_station_ratio r e f A p hp
    ⟨N, e, id, Function.injective_id, v, fun _ => rfl, fun x => (comm x).symm,
     fun _ => rfl, columns, cup, alt, hs₀, hr, a, traceA, detA⟩
    n hn t d hd W hs lift incl rep logUnit sigma correction normalized disc quad small regular
    planes e₀ U D m hu hD data

#print axioms SignedMarking.of_station_coordinates
end Q484.JointCrystal
