import Q484.CrystalFull.TransportPowerKillComposite

namespace Q484.Crystal
open MvPolynomial
universe u
set_option maxHeartbeats 3500000

theorem transport_power_kill_fraction {S C σ : Type*} [CommRing S] [CommRing C]
    {p r : ℕ} [Fact p.Prime] [CharP S p]
    (f g : C →+* S) (a b : σ → S) (P D : MvPolynomial σ C)
    (hc : ∀ c, g c = (f c)^(p^r)) (hv : ∀ i, b i = a i^(p^r))
    (x y : S) (hx : x * eval₂ f a D = eval₂ f a P) (hy : y * eval₂ g b D = eval₂ g b P)
    (hd : IsUnit (eval₂ f a D)) : y = x^(p^r) := by
  have eq : eval₂Hom g b = (iterateFrobenius S p r).comp (eval₂Hom f a) := by
    ext <;> simp [hc,hv,iterateFrobenius_def]
  have he (T : MvPolynomial σ C) : eval₂ g b T = (eval₂ f a T)^(p^r) :=
    DFunLike.congr_fun eq T
  apply (hd.pow (p^r)).mul_right_cancel
  rw [← mul_pow,hx,← he P,← he D,hy]

theorem transport_power_kill_fraction_coeff {S C σ : Type*} [CommRing S] [CommRing C]
    {p r : ℕ} [Fact p.Prime] [CharP S p]
    (f : C →+* S) (a b : σ → S) (P D P' D' : MvPolynomial σ C)
    (hP : ∀ j, f (P'.coeff j) = (f (P.coeff j))^(p^r))
    (hD : ∀ j, f (D'.coeff j) = (f (D.coeff j))^(p^r)) (hv : ∀ i, b i = a i^(p^r))
    (x y : S) (hx : x * eval₂ f a D = eval₂ f a P) (hy : y * eval₂ f b D' = eval₂ f b P')
    (hd : IsUnit (eval₂ f a D)) : y = x^(p^r) := by
  let g := (iterateFrobenius S p r).comp f
  have hh (T T' : MvPolynomial σ C) (h : ∀ j, f (T'.coeff j) = (f (T.coeff j))^(p^r)) :
      eval₂ f b T' = eval₂ g b T := by
    have e : MvPolynomial.map f T' = MvPolynomial.map g T := by
      ext j
      rw [coeff_map,coeff_map]
      exact h j
    rw [← eval_map,← eval_map,e]
  rw [hh D D' hD,hh P P' hP] at hy
  exact transport_power_kill_fraction (p := p) (r := r) f g a b P D (fun _ => rfl) hv x y hx hy hd

variable {R : Type u} [CommRing R] {I : Ideal R}
    {W A : WeierstrassCurve.Affine R} [A.IsElliptic] {q : ℕ}
    {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
    [Algebra R X] [Algebra R Y] [Algebra R Z]
    [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]
    {L M J : Type u}

theorem TransportPowerCoordinates.ofOverlap
    (a : PrimitiveCover R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) X Y Z L M J)
    (i : L) (j : M) (k : J) (hl : a.l i = k) (hr : a.r j = k)
    (b : W.CoordinateRing →ₐ[R] X) (d : pdInfinityRing W →ₐ[R] Y)
    (hb : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (b (traceFrobX W)) = π ((a.left.f i (traceFrobX A))^q) ∧
      π (b (traceFrobY W)) = π ((a.left.f i (traceFrobY A))^q))
    (hd : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (d (traceFrobT W)) = π ((a.right.f j (traceFrobT A))^q) ∧
      π (d (traceFrobZ W)) = π ((a.right.f j (traceFrobZ A))^q)) :
    TransportPowerCoordinates I A W q Z (a.left.f i) (a.right.f j) b d := by
  have h₁ := a.lf i
  have h₂ := a.rf j
  rw [hl] at h₁
  rw [hr] at h₂
  refine ⟨?_,?_,hb,hd⟩
  · rw [← h₂,← h₁,← h₂,← map_mul]
    exact congrArg (a.both.f k) (trace_transport_overlap_coordinates A).1
  · rw [← h₁,← h₂,← map_mul]
    exact (congrArg (a.both.f k) (trace_transport_overlap_coordinates A).2).trans (map_one _)

#print axioms transport_power_kill_fraction
#print axioms TransportPowerCoordinates.ofOverlap
end Q484.Crystal
