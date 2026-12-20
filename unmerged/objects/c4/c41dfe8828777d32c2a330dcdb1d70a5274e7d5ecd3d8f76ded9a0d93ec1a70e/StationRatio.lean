import Q484.SingleCrystal.MarkedStation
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

theorem SignedMarking.of_station_ratio
    {s : Basis (Fin 2) K N} {v : N →ₗ[K] N}
    {Q : G →ₗ[ℚ] K} {R : G →ₗ[ℚ] G →ₗ[ℚ] K} {P : Basis I ℚ G}
    {M : Type} [AddCommGroup M] [Module K M]
    (r : Basis (Fin 2) K M) (e : M ≃ₗ[K] N) (f : M →ₗ[K] M)
    (A : Matrix (Fin 2) (Fin 2) F)
    (p : ℕ) (hp : p.Prime) (frob : CurveFrobenius r s e f v A p)
    (n : ℤ) (hn : n ≠ 0) (t : I → K) (d : ℕ) (hd : 0 < d)
    (W : WeierstrassCurve.Affine ℤ) (hs : ∀ x y, R x y = R y x)
    (lift : I → Pts W
)
    (incl : Pts W →+ G
)
    (rep : ∀ i, incl (lift i) = P i
)
    (logUnit : Kˣ →* Multiplicative K
)
    (sigma : Pts W → K
)
    (correction : Pts W → K
)
    (normalized : BernardiNormalized
    (bernardiHeight (bernardiUpperLog logUnit) bernardiX (fun x => sigma x * correction x))
    (fun x => R (incl x) (incl x))
)
    (disc : AddSubgroup (Pts W)
)
    (quad : ∀ x y : disc,
    let b := bernardiHeight (bernardiUpperLog logUnit) bernardiX
      (fun z => sigma z * correction z)
    b ↑(x+y) + b ↑(x-y) = 2*b ↑x + 2*b ↑y
)
    (small : ∀ i, d • lift i ∈ disc
)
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
  have nz : ∀ i, d • lift i ≠ 0 := by
    intro i h
    have he := congrArg incl h
    rw [map_nsmul, rep, map_zero] at he
    have hq := congrArg (fun z => P.repr z i) he
    simp [Basis.repr_self, hd.ne'] at hq
  have addnz : ∀ i j, d • lift i + d • lift j ≠ 0 := by
    intro i j h
    have he := congrArg incl h
    rw [map_add, map_nsmul, map_nsmul, rep, rep, map_zero] at he
    have hq := congrArg (fun z => P.repr z i) he
    by_cases hij : j = i
    · subst j
      simp [Basis.repr_self] at hq
      have : (0 : ℚ) < d := by exact_mod_cast hd
      linarith
    · simp [Basis.repr_self, hij, Ne.symm hij, hd.ne'] at hq
  exact SignedMarking.of_station r e f A p hp frob n hn t (fun j : J =>
    let x := d • lift j.val.1
    let y := d • lift j.val.2
    let den := fun z : Pts W => (Nat.sqrt (bernardiX z).den : K)
    bernardiUpperLog logUnit
      (den (x+y)*sigma x*sigma y/(den x*den y*sigma (x+y))) + t j.val.1 * Q (incl y)) d hd W hs
    ⟨lift, incl, rep, logUnit, sigma, correction, normalized, disc, quad, small,
      regular, nz, addnz, fun _ => rfl⟩ planes e₀ U D m hu hD data

#print axioms SignedMarking.of_station_ratio
end Q484.JointCrystal
