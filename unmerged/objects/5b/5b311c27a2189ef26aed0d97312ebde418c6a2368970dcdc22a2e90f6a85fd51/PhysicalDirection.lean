import Q484.JointCrystal.CurveBernardiTransport
import Q484.Signed.DirectionGlobal
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
local notation "J" => PairIndex I


open Q484.Signed

open Module

set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

private theorem curve_fine_height_physical [IsAlgClosed K] (n : ℤ) (hn : n ≠ 0)
    (q t : I → K) (g : J → K) (h : Sym2 I → K)
    (A : Matrix (Fin 2) (Fin 2) F) (B T : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (ht : T = B⁻¹ * A.map (algebraMap F K) * B)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (a b : matrixField F T) (ha : a ≠ 0)
    (formula : ∀ p : J, algebraMap (matrixField F T) K (a^2) * h (pairIndexEquiv I p) =
      g p - t p.val.1 * (algebraMap (matrixField F T) K a * q p.val.2) -
      algebraMap (matrixField F T) K b * (algebraMap (matrixField F T) K a * q p.val.1) *
        (algebraMap (matrixField F T) K a * q p.val.2))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0)
    (data : PhysicalByDegree (scaledMarks (n : K)
      (fun i j => if j = 0 then algebraMap (matrixField F T) K a * q i else t i) g)
      B U) :
    AlgebraicIndependent (matrixField F T) (Sum.elim q h) := by
  have tests := originalMarks_tests n hn _ g B (integerTests_by_degree _ B U hb hu data)
  have hm := marked_over_frobenius_of_integer_tests A _ B T hb ht hsep tests
  let e := (pairIndexEquiv I).symm
  let f : (I ⊕ I) ⊕ Sym2 I → MarkIndex I (PairIndex I) :=
    Sum.elim (Sum.elim (fun k => Sum.inl (k,0)) (fun k => Sum.inl (k,1)))
      (fun p => Sum.inr (e p))
  have hf : Function.Injective f := by
    rintro ((i | i) | i) ((j | j) | j) <;> simp [f]
  apply unscale_joint q h a ha
  refine fine_joint _ t (g ∘ e) _ (fun z => (e z).val.1) (fun z => (e z).val.2) b ?_ ?_
  · intro z
    simpa only [e, Equiv.apply_symm_apply, Function.comp_apply] using formula (e z)
  · have he : Sum.elim
        (fun p : I × Fin 2 => if p.2 = 0 then algebraMap (matrixField F T) K a * q p.1 else t p.1) g ∘ f =
        Sum.elim (Sum.elim (fun k => algebraMap (matrixField F T) K a * q k) t) (g ∘ e) := by
      funext z
      rcases z with (k | k) | k <;> simp [f]
    rw [← he]
    exact hm.comp f hf

private theorem curve_signed_transport_physical [IsAlgClosed K] {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (comm : ∀ x, v (e x) = e (f x))
    (A : Matrix (Fin 2) (Fin 2) F)
    (href : LinearMap.toMatrix r r f = A.map (algebraMap F K))
    (hvol : (LinearMap.toMatrix r s e.toLinearMap).det = 1)
    (p : ℕ) (hp : p.Prime) (n : ℤ) (hn : n ≠ 0) (q t : I → K) (g : J → K) (h : Sym2 I → K)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det) :
    let B := LinearMap.toMatrix s r e.symm.toLinearMap
    let T := LinearMap.toMatrix s s v
    ∀ (a b : matrixField F T) (ha : a ≠ 0)
    (formula : ∀ p : J, algebraMap (matrixField F T) K (a^2) * h (pairIndexEquiv I p) =
      g p - t p.val.1 * (algebraMap (matrixField F T) K a * q p.val.2) -
      algebraMap (matrixField F T) K b * (algebraMap (matrixField F T) K a * q p.val.1) *
        (algebraMap (matrixField F T) K a * q p.val.2))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0)
    (data : PhysicalByDegree (scaledMarks (n : K)
      (fun i j => if j = 0 then algebraMap (matrixField F T) K a * q i else t i) g)
      B U),
    let φ := LinearMap.toMatrix s s ((p : K)⁻¹ • v)
    AlgebraicIndependent (matrixField F φ) (Sum.elim q h) ∧
      ∃ α β : matrixField F φ, (α : K) = φ 0 0 ∧ (β : K) = φ 1 0 ∧
        (α : K) = T 0 0 / (p : K) ∧ (β : K) = T 1 0 / (p : K) := by
  intro B T a b ha formula U hu data φ
  obtain ⟨_,hb,ht⟩ := frame_direction r s e f v comm A href hvol
  have hi := curve_fine_height_physical n hn q t g h A B T hb ht hsep
    a b ha formula U hu data
  have scale : φ = (p : K)⁻¹ • T := map_smul (LinearMap.toMatrix s s) _ v
  exact fine_crystal_scale (F := F) q h T φ p (Nat.cast_ne_zero.mpr hp.ne_zero) scale hi


private theorem curve_bernardi_transport_physical [IsAlgClosed K] {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (comm : ∀ x, v (e x) = e (f x))
    (A : Matrix (Fin 2) (Fin 2) F)
    (href : LinearMap.toMatrix r r f = A.map (algebraMap F K))
    (hvol : (LinearMap.toMatrix r s e.toLinearMap).det = 1)
    (p : ℕ) (hp : p.Prime) (n : ℤ) (hn : n ≠ 0)
    {G : Type*} [AddCommGroup G] (Q : G →+ K) (P : I → G) (H : G → K)
    (t : I → K) (g : J → K) (h : Sym2 I → K) (d : ℕ) (hd : 0 < d) (b₂ : ℤ)
    (polar : ∀ j : J, h (pairIndexEquiv I j) = heightPolar H (P j.val.1) (P j.val.2))
    (pair : ∀ j : J, (d : K)^2 * heightPolar H (P j.val.1) (P j.val.2) =
      g j - t j.val.1 * Q (d • P j.val.2) - (b₂ : K)/12 * Q (d • P j.val.1) * Q (d • P j.val.2))
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0)
    (data : PhysicalByDegree (scaledMarks (n : K)
      (fun i j => if j = 0 then Q (d • P i) else t i) g)
      (LinearMap.toMatrix s r e.symm.toLinearMap) U) :
    let T := LinearMap.toMatrix s s v
    let φ := LinearMap.toMatrix s s ((p : K)⁻¹ • v)
    AlgebraicIndependent (matrixField F φ) (Sum.elim (fun i => Q (P i)) h) ∧
      ∃ α β : matrixField F φ, (α : K) = φ 0 0 ∧ (β : K) = φ 1 0 ∧
        (α : K) = T 0 0 / (p : K) ∧ (β : K) = T 1 0 / (p : K) := by
  intro T φ
  refine curve_signed_transport_physical r s e f v comm A href hvol p hp n hn
    (fun i => Q (P i)) t g h hsep (d : matrixField F T) ((b₂ : matrixField F T)/12)
    (Nat.cast_ne_zero.mpr hd.ne') ?_ U hu ?_
  · intro j
    simpa only [polar,map_pow,map_natCast,map_div₀,map_intCast,map_ofNat,map_nsmul,nsmul_eq_mul]
      using pair j
  · simpa only [map_natCast,map_nsmul,nsmul_eq_mul] using data


theorem signed_direction_physical [IsAlgClosed K] {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (comm : ∀ x, v (e x) = e (f x))
    (A : Matrix (Fin 2) (Fin 2) F)
    (href : LinearMap.toMatrix r r f = A.map (algebraMap F K))
    (hvol : (LinearMap.toMatrix r s e.toLinearMap).det = 1)
    (p : ℕ) (hp : p.Prime) (n : ℤ) (hn : n ≠ 0)
    {G : Type} [AddCommGroup G] [Module ℚ G] (Q : G →ₗ[ℚ] K)
    (R : G →ₗ[ℚ] G →ₗ[ℚ] K) (hs : ∀ x y, R x y = R y x)
    (P : Basis I ℚ G) (H : G → K)
    (t : I → K) (g : J → K) (d : ℕ) (hd : 0 < d) (b₂ : ℤ)
    (polar : ∀ j : J, R (P j.val.1) (P j.val.2) = heightPolar H (P j.val.1) (P j.val.2))
    (pair : ∀ j : J, (d : K)^2 * heightPolar H (P j.val.1) (P j.val.2) =
      g j - t j.val.1 * Q (d • P j.val.2) - (b₂ : K)/12 * Q (d • P j.val.1) * Q (d • P j.val.2))
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0)
    (data : PhysicalByDegree (scaledMarks (n : K)
      (fun i j => if j = 0 then Q (d • P i) else t i) g)
      (LinearMap.toMatrix s r e.symm.toLinearMap) U) :
    let T := LinearMap.toMatrix s s v
    let φ := LinearMap.toMatrix s s ((p : K)⁻¹ • v)
    AlgebraicIndependent (matrixField F φ) (directionEntries Q R hs P) ∧
      ∃ α β : matrixField F φ, (α : K) = φ 0 0 ∧ (β : K) = φ 1 0 ∧
        (α : K) = T 0 0 / (p : K) ∧ (β : K) = T 1 0 / (p : K) := by
  intro T φ
  let h : Sym2 I → K := Sym2.lift ⟨fun i j => R (P i) (P j), fun _ _ => hs _ _⟩
  refine curve_bernardi_transport_physical r s e f v comm A href hvol p hp n hn Q.toAddMonoidHom
    (fun i => P i) H t g h d hd b₂ ?_ pair hsep U hu data
  intro j
  exact polar j

#print axioms signed_direction_physical

end Q484.JointCrystal

