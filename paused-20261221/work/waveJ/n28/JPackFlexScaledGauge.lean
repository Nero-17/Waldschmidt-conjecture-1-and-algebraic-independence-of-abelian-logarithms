import Q484.Katz.Entry77Gauge
namespace Q484.Katz
variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem entry77Gauge_scaled (D : R →+ R)
    (prodRule : ∀ a b, D (a*b) = D a*b+a*D b)
    (h k : R) (hk : h*k = 1)
    (x : R) (dx : D x = h*(2*x*(x-1)))
    (Y : Matrix (Fin 2) (Fin 2) R)
    (hy : Y.map D = h • (entry77GaugeA x * Y)) :
    (entry77GaugeU x * Y).map D =
      h • (!![(0 : R),1;-(x*(x-1)),0] * (entry77GaugeU x * Y)) := by
  let D' : R →+ R :=
    { toFun := fun a => k * D a
      map_zero' := by simp
      map_add' := by intro a b; simp [mul_add] }
  have prodRule' : ∀ a b, D' (a*b) = D' a*b+a*D' b := by
    intro a b
    change k * D (a*b) = k*D a*b+a*(k*D b)
    rw [prodRule]
    ring
  have kh : k*h = 1 := by rw [mul_comm,hk]
  have dx' : D' x = 2*x*(x-1) := by
    change k*D x = _
    rw [dx,← mul_assoc,kh,one_mul]
  have hy' : Y.map D' = entry77GaugeA x * Y := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M i j) hy
    change D (Y i j) = h * (entry77GaugeA x * Y) i j at hij
    change k * D (Y i j) = (entry77GaugeA x * Y) i j
    rw [hij,← mul_assoc,kh,one_mul]
  cases subsingleton_or_nontrivial R with
  | inl hs =>
    letI : Subsingleton R := hs
    exact Subsingleton.elim _ _
  | inr hn =>
    letI : Nontrivial R := hn
    letI : CharZero R := ⟨by
      intro m n he
      have hq : (m : ℚ) = (n : ℚ) := by
        apply (algebraMap ℚ R).injective
        simpa only [map_natCast] using he
      exact_mod_cast hq⟩
    rw [← entry77Gauge D' prodRule' x dx' Y hy']
    ext i j
    change D ((entry77GaugeU x * Y) i j) = h*(k*D ((entry77GaugeU x * Y) i j))
    rw [← mul_assoc,hk,one_mul]

theorem entry77Gauge_scaled_second (D : R →+ R)
    (prodRule : ∀ a b, D (a*b) = D a*b+a*D b)
    (h k : R) (hk : h*k = 1) (dh : D h = 0)
    (x : R) (dx : D x = h*(2*x*(x-1)))
    (Y : Matrix (Fin 2) (Fin 2) R)
    (hy : Y.map D = h • (entry77GaugeA x * Y)) (j : Fin 2) :
    D (D ((entry77GaugeU x * Y) 0 j)) =
      -(h^2*(x*(x-1))) * (entry77GaugeU x * Y) 0 j := by
  have hg := entry77Gauge_scaled D prodRule h k hk x dx Y hy
  have h0 : D ((entry77GaugeU x * Y) 0 j) = h * (entry77GaugeU x * Y) 1 j := by
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 j) hg
    let Z := entry77GaugeU x * Y
    change D (Z 0 j) = h * ((!![0,1;-(x*(x-1)),0] * Z) 0 j) at hij
    rw [Matrix.mul_apply,Fin.sum_univ_two] at hij
    change D (Z 0 j) = h * (0 * Z 0 j + 1 * Z 1 j) at hij
    simpa only [zero_mul,one_mul,zero_add] using hij
  have h1 : D ((entry77GaugeU x * Y) 1 j) =
      h * (-(x*(x-1)) * (entry77GaugeU x * Y) 0 j) := by
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 j) hg
    let Z := entry77GaugeU x * Y
    change D (Z 1 j) = h * ((!![0,1;-(x*(x-1)),0] * Z) 1 j) at hij
    rw [Matrix.mul_apply,Fin.sum_univ_two] at hij
    change D (Z 1 j) = h * (-(x*(x-1)) * Z 0 j + 0 * Z 1 j) at hij
    simpa only [zero_mul,add_zero] using hij
  rw [h0,prodRule,dh,h1]
  ring

end Q484.Katz
