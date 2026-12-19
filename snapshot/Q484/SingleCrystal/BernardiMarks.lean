import Q484.SignedOrders.Marking
import Q484.Signed.SigmaUpperLog
import Q484.Height.BernardiRegular
import Q484.Height.BernardiCoordinates

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout Q484.Signed Module
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
variable {G N : Type} [AddCommGroup G] [Module ℚ G] [AddCommGroup N] [Module K N]
local notation "J" => PairIndex I
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem diagonal_polar (R : G →ₗ[ℚ] G →ₗ[ℚ] K)
    (hs : ∀ x y, R x y = R y x) (x y : G) :
    R x y = heightPolar (fun z => R z z) x y := by
  simp only [heightPolar, map_add, LinearMap.add_apply, hs y x]
  ring

abbrev BernardiRationalPoints (W : WeierstrassCurve.Affine ℤ) :=
  (W.map (Int.castRingHom ℚ)).Point
local notation "Pts" => BernardiRationalPoints

/-- Data on the selected rational points, including the sums on the diagonal.
The second sigma is the corrected Bernardi sigma. -/
structure BernardiMarks (W : WeierstrassCurve.Affine ℤ)
    (Q : G →ₗ[ℚ] K) (R : G →ₗ[ℚ] G →ₗ[ℚ] K) (P : Basis I ℚ G)
    (t : I → K) (g : J → K) (d : ℕ) where
  lift : I → Pts W
  incl : Pts W →+ G
  rep : ∀ i, incl (lift i) = P i
  logUnit : Kˣ →* Multiplicative K
  sigma : Pts W → K
  correction : Pts W → K
  normalized : BernardiNormalized
    (bernardiHeight (bernardiUpperLog logUnit) bernardiX (fun x => sigma x * correction x))
    (fun x => R (incl x) (incl x))
  disc : AddSubgroup (Pts W)
  quad : ∀ x y : disc,
    let b := bernardiHeight (bernardiUpperLog logUnit) bernardiX
      (fun z => sigma z * correction z)
    b ↑(x+y) + b ↑(x-y) = 2*b ↑x + 2*b ↑y
  small : ∀ i, d • lift i ∈ disc
  regular : ∀ x ∈ disc, x ≠ 0 →
    (Nat.sqrt (bernardiX x).den : K) ≠ 0 ∧ sigma x ≠ 0 ∧ correction x ≠ 0 ∧
    bernardiUpperLog logUnit (correction x) = (W.b₂ : K) * Q (incl x)^2 / 24
  nonzero : ∀ i, d • lift i ≠ 0
  sum_ne : ∀ i j, d • lift i + d • lift j ≠ 0
  ratio : ∀ j : J,
    let x := d • lift j.val.1
    let y := d • lift j.val.2
    let den := fun z : Pts W => (Nat.sqrt (bernardiX z).den : K)
    g j = bernardiUpperLog logUnit
      (den (x+y)*sigma x*sigma y/(den x*den y*sigma (x+y))) + t j.val.1 * Q (incl y)

theorem BernardiMarks.pair {W : WeierstrassCurve.Affine ℤ}
    {Q : G →ₗ[ℚ] K} {R : G →ₗ[ℚ] G →ₗ[ℚ] K} {P : Basis I ℚ G}
    {t : I → K} {g : J → K} {d : ℕ} (a : BernardiMarks W Q R P t g d) (j : J) :
    (d : K)^2 * heightPolar (fun z => R z z) (P j.val.1) (P j.val.2) =
      g j - t j.val.1 * Q (d • P j.val.2) -
        (W.b₂ : K)/12 * Q (d • P j.val.1) * Q (d • P j.val.2) := by
  let den := fun z : Pts W => (Nat.sqrt (bernardiX z).den : K)
  let h := fun z : Pts W => 2 * (bernardiUpperLog a.logUnit (den z / a.sigma z) -
    (W.b₂ : K) * Q (a.incl z)^2 / 24)
  have eval (x : Pts W) (hx : x ∈ a.disc) (hn : x ≠ 0) :
      h x = R (a.incl x) (a.incl x) := by
    obtain ⟨hd,hs,he,hc⟩ := a.regular x hx hn
    have eq := a.normalized.on_subgroup a.disc a.quad x hx
    simp only [bernardiHeight, if_neg hn, Rat.cast_natCast] at eq
    exact (bernardi_correction _ (bernardiUpperLog_mul a.logUnit) (den x) (a.sigma x)
      (a.correction x) (W.b₂ : K) (Q (a.incl x)) hd hs he hc).symm.trans eq.symm
  let x := d • a.lift j.val.1
  let y := d • a.lift j.val.2
  have hx : x ∈ a.disc := a.small _
  have hy : y ∈ a.disc := a.small _
  have hp := a.disc.add_mem hx hy
  obtain ⟨dx,sx,_⟩ := a.regular x hx (a.nonzero _)
  obtain ⟨dy,sy,_⟩ := a.regular y hy (a.nonzero _)
  obtain ⟨dp,sp,_⟩ := a.regular (x+y) hp (a.sum_ne _ _)
  have eq := bernardi_pairing _ (bernardiUpperLog_mul a.logUnit) den a.sigma h
    (fun z => Q (a.incl z)) x y (W.b₂ : K) (t j.val.1) (g j) dx dy dp sx sy sp
    (by simp only [map_add]) (fun _ _ => rfl) (a.ratio j)
  unfold heightPolar at eq ⊢
  rw [eval _ hp (a.sum_ne _ _), eval _ hx (a.nonzero _), eval _ hy (a.nonzero _)] at eq
  simp only [x, y, map_add, map_nsmul, a.rep, LinearMap.add_apply,
    LinearMap.smul_apply, nsmul_eq_mul] at eq ⊢
  linear_combination eq

theorem SignedMarking.of_bernardi
    {s : Basis (Fin 2) K N} {v : N →ₗ[K] N}
    {Q : G →ₗ[ℚ] K} {R : G →ₗ[ℚ] G →ₗ[ℚ] K} {P : Basis I ℚ G}
    {M : Type} [AddCommGroup M] [Module K M]
    (r : Basis (Fin 2) K M) (e : M ≃ₗ[K] N) (f : M →ₗ[K] M)
    (comm : ∀ x, v (e x) = e (f x))
    (A : Matrix (Fin 2) (Fin 2) F)
    (href : LinearMap.toMatrix r r f = A.map (algebraMap F K))
    (hvol : (LinearMap.toMatrix r s e.toLinearMap).det = 1)
    (n : ℤ) (hn : n ≠ 0) (t : I → K) (g : J → K) (d : ℕ) (hd : 0 < d)
    (W : WeierstrassCurve.Affine ℤ) (hs : ∀ x y, R x y = R y x)
    (marks : BernardiMarks W Q R P t g d)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hD : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (n : K)
      (fun i j => if j = 0 then Q (d • P i) else t i) g)
      (LinearMap.toMatrix s r e.symm.toLinearMap) U (rawFrame U D m)) :
    SignedMarking F s v Q R P :=
  .of_window r e f comm A href hvol n hn (fun z => R z z) t g d hd W.b₂
    (fun _ => diagonal_polar R hs _ _) marks.pair hsep e₀ U D m hu hD data

#print axioms SignedMarking.of_bernardi
end Q484.JointCrystal
