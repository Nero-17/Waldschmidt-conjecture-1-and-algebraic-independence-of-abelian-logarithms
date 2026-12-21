import JMNSevenPaper
import JMNSevenChart
namespace Q484.Curve
open Polynomial
variable {F S L : Type} [Field F] [CommRing S] [IsDomain S] [Field L] [Algebra F S] [Algebra F L]
theorem n7_pair_relation_fraction_direct (t u : S)
    (h : Algebra.trdeg F (FractionRing S) ≤ 1) :
    ∃ P : Polynomial (Polynomial F), P ≠ 0 ∧ P.eval₂ (aeval t : F[X] →ₐ[F] S).toRingHom u = 0 := by
  classical
  let e : MvPolynomial Bool F →ₐ[F] Polynomial (Polynomial F) := MvPolynomial.aeval
    (fun b : Bool => if b then X else C X)
  let d : Polynomial (Polynomial F) →+* MvPolynomial Bool F :=
    eval₂RingHom (aeval (MvPolynomial.X false : MvPolynomial Bool F) :
      F[X] →ₐ[F] MvPolynomial Bool F).toRingHom (MvPolynomial.X true)
  let f : Polynomial (Polynomial F) →+* S := eval₂RingHom (aeval t : F[X] →ₐ[F] S).toRingHom u
  let g : MvPolynomial Bool F →ₐ[F] S := MvPolynomial.aeval
    (fun b : Bool => if b then u else t)
  have hd : d.comp e.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [d, e, Polynomial.algebraMap_apply]
    · intro b
      cases b <;> simp [d, e]
  have hf : f.comp e.toRingHom = g.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f, e, g, Polynomial.algebraMap_apply]
    · intro b
      cases b <;> simp [f, e, g]
  have hi : ¬ Function.Injective g := by
    intro hinj
    let j := IsScalarTower.toAlgHom F S (FractionRing S)
    have hj : Function.Injective j := IsFractionRing.injective S (FractionRing S)
    have heval : MvPolynomial.aeval (fun b : Bool => j (if b then u else t)) =
        j.comp g := by
      ext i
      simp [g]
    have ha : AlgebraicIndependent F (fun b : Bool => j (if b then u else t)) := by
      change Function.Injective (MvPolynomial.aeval (fun b : Bool => j (if b then u else t)) :
        MvPolynomial Bool F →ₐ[F] FractionRing S)
      rw [heval]
      exact hj.comp hinj
    have ht : (2 : Cardinal) ≤ Algebra.trdeg F (FractionRing S) := by
      simpa using ha.cardinalMk_le_trdeg
    exact (by norm_num : ¬ (2 : Cardinal) ≤ 1) (ht.trans h)
  unfold Function.Injective at hi
  push_neg at hi
  obtain ⟨p, q, he, hn⟩ := hi
  refine ⟨e (p - q), ?_, ?_⟩
  · intro hz
    have hh : d (e (p - q)) = p - q := DFunLike.congr_fun hd _
    rw [hz, map_zero] at hh
    exact hn (sub_eq_zero.mp hh.symm)
  · change f (e (p - q)) = 0
    exact (DFunLike.congr_fun hf (p - q)).trans (by change g (p-q) = 0; rw [map_sub, he, sub_self])

theorem n7_hit_fraction_direct_injective (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (h : Algebra.trdeg F (FractionRing S) ≤ 1) :
    Function.Injective x := by
  intro a b hab
  by_contra hne
  let u := a - b
  have hu : u ≠ 0 := sub_ne_zero.mpr hne
  have hx : x u = 0 := by simp [u, hab]
  obtain ⟨P,hP,hz⟩ := n7_pair_relation_fraction_direct t u h
  let e : Polynomial (Polynomial F) →+* S := eval₂RingHom (aeval t : F[X] →ₐ[F] S).toRingHom u
  change e P = 0 at hz
  have ex : e X = u := by simp [e]
  have ec (p : Polynomial F) : e (C p) = aeval t p := by simp [e]
  suffices aux : ∀ n : ℕ, ∀ Q : Polynomial (Polynomial F), Q.natDegree ≤ n →
      Q ≠ 0 → e Q = 0 → False from aux _ P le_rfl hP hz
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hdeg hn hzero
    by_cases hc : Q.coeff 0 = 0
    · obtain ⟨R, hr⟩ := X_dvd_iff.mpr hc
      have hr0 : R ≠ 0 := by intro h0; apply hn; rw [hr, h0, mul_zero]
      rw [hr, natDegree_X_mul hr0] at hdeg
      rw [hr, map_mul, ex] at hzero
      exact ih R.natDegree (by omega) R le_rfl hr0 ((mul_eq_zero.mp hzero).resolve_left hu)
    · have hd : X ∣ Q - C (Q.coeff 0) := X_dvd_iff.mpr (by simp)
      obtain ⟨R, hr⟩ := hd
      have he := congrArg e hr
      rw [map_sub, hzero, ec, map_mul, ex, zero_sub] at he
      exact n7_chart_nonzero_of_cleared_relation x t ht u (-(e R)) (Q.coeff 0) hc
        (by rw [mul_neg, ← he, neg_neg]) hx

-- Manuscript lines 4648–4649, without expanding the supremum defining trdeg.
theorem n7_hit_minor_fraction_direct (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (hk : Algebra.trdeg F (FractionRing S) ≤ 1)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι S) :
    (M.map x).det ≠ 0 ↔ M.det ≠ 0 := by
  have hi := n7_hit_fraction_direct_injective x t ht hk
  have hd : (M.map x).det = x M.det := (RingHom.map_det x.toRingHom M).symm
  rw [hd]
  exact not_congr (show x M.det = 0 ↔ M.det = 0 from
    ⟨fun h => hi (h.trans (map_zero x).symm), fun h => by rw [h, map_zero]⟩)
end Q484.Curve
