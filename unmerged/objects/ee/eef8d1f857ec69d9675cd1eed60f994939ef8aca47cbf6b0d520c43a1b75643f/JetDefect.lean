import Mathlib
namespace Q484.CrystalFull
variable {F S : Type*} [Field F] [CharZero F] [CommRing S] [Algebra F S]

set_option maxHeartbeats 1400000 in
theorem jetDefect_variation (D J : Derivation F S S)
    (comm : ∀ z, J (D z) = D (J z))
    (X Y b C B α β k l v w : S)
    (curve : Y^2 = 4*X^3-2*C*X-B)
    (hk : 6*k = C*β) (hl : 2*l = β)
    (hc : D C = -4*α*C-3*β*B)
    (hv : D v = α*v+β*w) (hw : D w = -k*v-α*w)
    (jc : J C = 0) (ja : J α = 0) (jb : J β = 0)
    (jk : J k = 0) (jl : J l = 0)
    (jx : J X = Y*v) (jy : J Y = (6*X^2-C)*v) (jt : J b = X*v+w) :
    let E := D X - (β*Y*b - 2*β*X^2 - 2*α*X + 4*k)
    let G := D Y - (β*(6*X^2-C)*b - (3*α+3*β*X)*Y)
    let T := D b - ((β*X-α)*b-l*Y)
    J E = v*G ∧ J G = 12*X*v*E ∧ J T = v*E := by
  have dn (δ : Derivation F S S) (n : ℕ) : δ (n:S) = 0 := by
    simpa only [map_natCast] using δ.map_algebraMap (n:F)
  have d6 : D 6 = 0 := by simpa using dn D 6
  have j2 : J 2 = 0 := by simpa using dn J 2
  have j3 : J 3 = 0 := by simpa using dn J 3
  have j4 : J 4 = 0 := by simpa using dn J 4
  have j6 : J 6 = 0 := by simpa using dn J 6
  intro E G T
  refine ⟨?_,?_,?_⟩
  · simp only [E,G,map_sub,map_add,comm,jx,Derivation.leibniz,smul_eq_mul,
      sq,jx,jy,jt,ja,jb,jk,j2,j4,hv]
    ring
  · simp only [G,E,map_sub,map_add,comm,jy,Derivation.leibniz,smul_eq_mul,
      sq,jx,jy,jt,ja,jb,jc,j3,j6,d6,hv,hc]
    linear_combination 3*β*v*curve + 8*X*v*hk
  · simp only [T,E,map_sub,map_add,comm,jt,Derivation.leibniz,smul_eq_mul,
      jx,jy,jt,ja,jb,jl,hv,hw]
    have hu : IsUnit (2:S) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2:F) ≠ 0 by norm_num)).map (algebraMap F S)
    apply hu.mul_right_inj.mp
    linear_combination (6*X^2-C)*v*hl + v*hk

end Q484.CrystalFull



