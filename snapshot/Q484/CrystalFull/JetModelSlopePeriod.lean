import Q484.CrystalFull.JetModelSlope
import Q484.Crystal.TracePeriodLattice

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height
open scoped PeriodPair
set_option maxHeartbeats 2200000

theorem jetModelSlope_zeta (L : PeriodPair)
    (secant : ∀ u ∉ L.lattice, ∀ w ∉ L.lattice, ℘[L] u ≠ ℘[L] w →
      ℘[L] (u+w) = ((℘'[L] u-℘'[L] w)/(2*(℘[L] u-℘[L] w)))^2 - ℘[L] u - ℘[L] w)
    (z w : ℂ) (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (h : ℘[L] z ≠ ℘[L] w) :
    tracePeriodZeta L (z+w) - tracePeriodZeta L z - tracePeriodZeta L w =
      (℘'[L] z-℘'[L] w)/(2*(℘[L] z-℘[L] w)) := by
  have count : ((L.latticeᶜ : Set ℂ)ᶜ).Countable := by
    rw [compl_compl]
    exact countable_of_Lindelof_of_discrete (X := L.lattice)
  refine trace_zeta_connected L.g₂ L.g₃ ℘[L] ℘'[L] (tracePeriodZeta L) L.latticeᶜ
    L.derivWeierstrassP_sq (trace_period_dx L) (trace_period_dy L) (trace_period_zeta_deriv L)
    ?_ (fun u _ => trace_zeta_domain ℘[L] L.latticeᶜ L.isClosed_lattice.isOpen_compl count
      (fun v hv => (trace_period_dx L v hv).differentiableAt.differentiableWithinAt) u)
    (fun u hu hn => hu (by simpa using L.lattice.neg_mem hn))
    (fun u _ => L.weierstrassP_neg u) (fun u _ => L.derivWeierstrassP_neg u)
    (fun u _ => trace_period_zeta_neg L u) z w hz hw h
  intro u hu v hv hne
  refine ⟨?_,secant u hu v hv hne⟩
  intro hm
  apply hne
  have e : ℘[L] (-v+(u+v)) = ℘[L] (-v) := L.weierstrassP_add_coe (-v) ⟨_,hm⟩
  rwa [show -v+(u+v) = u by ring,L.weierstrassP_neg] at e

variable {k F : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)

theorem jetModelSlope_sep (P Q : D.toAffine.Point) (hp : N • P = 0) (hq : N • Q = 0)
    (np : P ≠ 0) (nq : Q ≠ 0)
    (sep : affineCoords D.toAffine P false ≠ affineCoords D.toAffine Q false) :
    affineCoords E.toAffine (jetLabelPoint e P) false ≠
      affineCoords E.toAffine (jetLabelPoint e Q) false := by
  have hn : Q ≠ -P := fun h => sep ((trace_slope_coordinate_iff D.toAffine P Q np nq).mpr (.inr h))
  let p : killedBy N D.toAffine.Point := ⟨P,hp⟩
  let q : killedBy N D.toAffine.Point := ⟨Q,hq⟩
  rw [jetLabelPoint_val e P hp,jetLabelPoint_val e Q hq]
  apply trace_slope_coordinate
  · intro h
    have eq : e.symm p = 0 := Subtype.ext h
    exact np (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  · intro h
    have eq : e.symm q = 0 := Subtype.ext h
    exact nq (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  · intro h
    have eq : e.symm q = e.symm p := Subtype.ext h
    exact sep (congrArg (fun T => affineCoords D.toAffine T false)
      (congrArg Subtype.val (e.symm.injective eq)).symm)
  · intro h
    have eq : e.symm q = -e.symm p := Subtype.ext h
    rw [← map_neg] at eq
    exact hn (congrArg Subtype.val (e.symm.injective eq))

theorem jetModelSlope_descend (pos : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2) (j : F →+* ℂ)
    (s : D.toAffine.Point → D.toAffine.Point → F) (b : D.toAffine.Point → ℂ)
    (add : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      affineCoords D.toAffine P false ≠ affineCoords D.toAffine Q false →
      b (P+Q) = b P + b Q - j (s P Q)) :
    ∃ B : D.toAffine.Point → F, ∀ P, N • P = 0 → P ≠ 0 → j (B P) = b P := by
  classical
  have lift (T : D.toAffine.Point) : ∃ y : F, N • T = 0 → T ≠ 0 → j y = b T := by
    by_cases h : N • T = 0 ∧ T ≠ 0
    · obtain ⟨R,hr,out⟩ := trace_slope_outside card T h.1 h.2 pos
      have tel := trace_slope_telescope b R T N (fun n => j (s (R+n • T) T)) h.1 (by
        intro n _
        obtain ⟨ne,ht,hn,_⟩ := trace_slope_orbit_outside h.1 out n
        rw [add_nsmul,one_nsmul,← add_assoc]
        apply add _ _ _ h.1 ne h.2 (trace_slope_coordinate D.toAffine T _ h.2 ne ht hn).symm
        rw [nsmul_add,← mul_nsmul,Nat.mul_comm n N,mul_nsmul,h.1,hr,nsmul_zero,add_zero])
      refine ⟨(∑ n ∈ Finset.range N, s (R+n • T) T)/(N:F),fun _ _ => ?_⟩
      rw [map_div₀,map_sum,map_natCast,← tel,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr pos.ne')]
    exact ⟨0,fun ht nt => (h ⟨ht,nt⟩).elim⟩
  choose B hB using lift
  exact ⟨B,hB⟩

theorem jetModelSlopePeriod (pos : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (j : F →+* ℂ) (L : PeriodPair)
    (secant : ∀ u ∉ L.lattice, ∀ w ∉ L.lattice, ℘[L] u ≠ ℘[L] w →
      ℘[L] (u+w) = ((℘'[L] u-℘'[L] w)/(2*(℘[L] u-℘[L] w)))^2 - ℘[L] u - ℘[L] w)
    (z : D.toAffine.Point → ℂ)
    (add : ∀ P Q, N • P = 0 → N • Q = 0 → z P + z Q - z (P+Q) ∈ L.lattice)
    (mem : ∀ P, N • P = 0 → P ≠ 0 → z P ∉ L.lattice)
    (coords : ∀ P, N • P = 0 → P ≠ 0 →
      ℘[L] (z P) = j (affineCoords E.toAffine (jetLabelPoint e P) false + E.b₂/12) ∧
      ℘'[L] (z P) = j (2*affineCoords E.toAffine (jetLabelPoint e P) true +
        E.a₁*affineCoords E.toAffine (jetLabelPoint e P) false + E.a₃)) :
    ∃ (η : L.lattice.toAddSubgroup →+ ℂ) (t : D.toAffine.Point → ℂ) (b : D.toAffine.Point → F),
      (∀ u ∉ L.lattice, ∀ w : L.lattice.toAddSubgroup,
        tracePeriodZeta L (u+w.val) = tracePeriodZeta L u + η w) ∧
      (∀ P, N • P = 0 → ∃ w : L.lattice.toAddSubgroup, w.val = N • z P ∧ (N:ℂ)*t P = η w) ∧
      (∀ P, N • P = 0 → P ≠ 0 → j (b P) = t P - tracePeriodZeta L (z P)) ∧
      JetModelSlopeLaw D E e b := by
  obtain ⟨η,quasi⟩ := trace_period_quasi L (tracePeriodZeta L) (trace_period_zeta_deriv L)
  obtain ⟨t,ht,period⟩ := trace_period_vector N pos L.lattice.toAddSubgroup η z add
  let X := fun P => affineCoords E.toAffine (jetLabelPoint e P) false + E.b₂/12
  let Y := fun P => 2*affineCoords E.toAffine (jetLabelPoint e P) true +
    E.a₁*affineCoords E.toAffine (jetLabelPoint e P) false + E.a₃
  let s := fun P Q => (Y P - Y Q)/(2*(X P - X Q))
  let B := fun P => t P - tracePeriodZeta L (z P)
  have valid (P Q : D.toAffine.Point) (hp : N • P = 0) (hq : N • Q = 0)
      (np : P ≠ 0) (nq : Q ≠ 0)
      (sep : affineCoords D.toAffine P false ≠ affineCoords D.toAffine Q false) :
      N • (P+Q) = 0 ∧ P+Q ≠ 0 := by
    refine ⟨by rw [nsmul_add,hp,hq,add_zero],fun h => ?_⟩
    exact sep ((trace_slope_coordinate_iff D.toAffine P Q np nq).mpr
      (.inr (eq_neg_of_add_eq_zero_right h)))
  have law (P Q : D.toAffine.Point) (hp : N • P = 0) (hq : N • Q = 0)
      (np : P ≠ 0) (nq : Q ≠ 0)
      (sep : affineCoords D.toAffine P false ≠ affineCoords D.toAffine Q false) :
      B (P+Q) = B P + B Q - j (s P Q) := by
    obtain ⟨h,n⟩ := valid P Q hp hq np nq sep
    obtain ⟨w,hw,tw⟩ := period P Q hp hq
    obtain ⟨hx,hy⟩ := coords P hp np
    obtain ⟨gx,gy⟩ := coords Q hq nq
    have ne : ℘[L] (z P) ≠ ℘[L] (z Q) := by
      rw [hx,gx]
      exact j.injective.ne (fun eq => jetModelSlope_sep D E e P Q hp hq np nq sep (add_right_cancel eq))
    have hz := jetModelSlope_zeta L secant _ _ (mem P hp np) (mem Q hq nq) ne
    rw [hw,quasi _ (mem _ h n) w,hx,hy,gx,gy] at hz
    unfold B s X Y
    rw [map_div₀,map_sub,map_mul,map_ofNat,map_sub,← hz]
    linear_combination -tw
  obtain ⟨b,hb⟩ := jetModelSlope_descend D pos card j s B law
  refine ⟨η,t,b,quasi,ht,hb,?_⟩
  intro P Q hp hq np nq sep
  obtain ⟨h,n⟩ := valid P Q hp hq np nq sep
  have he : b (P+Q) = b P + b Q - s P Q := by
    apply j.injective
    rw [map_sub,map_add,hb _ h n,hb _ hp np,hb _ hq nq,law P Q hp hq np nq sep]
  refine ⟨b P,b Q,0,0,s P Q,by rw [sub_zero],by rw [sub_zero],?_,?_⟩
  · rw [he]
  · rw [sub_zero,sub_zero]

theorem jetModelSlope_uniformization [DecidableEq ℂ] (pos : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (j : F →+* ℂ) (L : PeriodPair)
    (π : ℂ →+ (E.map j).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coord : ∀ z ∉ L.lattice,
      ℘[L] z = affineCoords (E.map j).toAffine (π z) false + (E.map j).b₂/12 ∧
      ℘'[L] z = 2*affineCoords (E.map j).toAffine (π z) true +
        (E.map j).a₁*affineCoords (E.map j).toAffine (π z) false + (E.map j).a₃)
    (surj : Function.Surjective π)
    (r : E.toAffine.Point →+ (E.map j).toAffine.Point) (inj : Function.Injective r)
    (xy : ∀ P, P ≠ 0 → ∀ a, affineCoords (E.map j).toAffine (r P) a =
      j (affineCoords E.toAffine P a)) :
    ∃ b : D.toAffine.Point → F, JetModelSlopeLaw D E e b := by
  choose z hz using fun P => surj (r (jetLabelPoint e P))
  have nz (P : D.toAffine.Point) (hp : N • P = 0) (np : P ≠ 0) : jetLabelPoint e P ≠ 0 := by
    rw [jetLabelPoint_val e P hp]
    intro h
    have eq : e.symm ⟨P,hp⟩ = 0 := Subtype.ext h
    exact np (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  have mem (P : D.toAffine.Point) (hp : N • P = 0) (np : P ≠ 0) : z P ∉ L.lattice := by
    intro h
    exact nz P hp np (inj ((hz P).symm.trans (((ker _).mpr h).trans (map_zero r).symm)))
  have add (P Q : D.toAffine.Point) (hp : N • P = 0) (hq : N • Q = 0) :
      z P + z Q - z (P+Q) ∈ L.lattice := by
    apply (ker _).mp
    rw [map_sub,map_add,hz,hz,hz,sub_eq_zero,← map_add]
    have hs : N • (P+Q) = 0 := by rw [nsmul_add,hp,hq,add_zero]
    rw [jetLabelPoint_val e _ hp,jetLabelPoint_val e _ hq,jetLabelPoint_val e _ hs]
    exact congrArg r (congrArg Subtype.val (map_add e.symm ⟨P,hp⟩ ⟨Q,hq⟩).symm)
  obtain ⟨_,_,b,_,_,_,hb⟩ := jetModelSlopePeriod D E e pos card j L
    (trace_period_secant (E.map j).toAffine L π ker coord) z add mem (by
      intro P hp np
      obtain ⟨hx,hy⟩ := coord (z P) (mem P hp np)
      rw [hz,xy _ (nz P hp np),WeierstrassCurve.map_b₂] at hx
      rw [hz,xy _ (nz P hp np),xy _ (nz P hp np)] at hy
      simp only [map_add,map_mul,map_div₀,map_ofNat]
      exact ⟨hx,hy⟩)
  exact ⟨b,hb⟩

theorem jetModelSlope_periodPair [DecidableEq ℂ] (pos : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (j : F →+* ℂ) (L : PeriodPair)
    (π : ℂ →+ (E.map j).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coord : ∀ z ∉ L.lattice,
      ℘[L] z = affineCoords (E.map j).toAffine (π z) false + (E.map j).b₂/12 ∧
      ℘'[L] z = 2*affineCoords (E.map j).toAffine (π z) true +
        (E.map j).a₁*affineCoords (E.map j).toAffine (π z) false + (E.map j).a₃)
    (surj : Function.Surjective π)
    : ∃ b : D.toAffine.Point → F, JetModelSlopeLaw D E e b := by
  letI : Algebra F ℂ := j.toAlgebra
  let r := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (Algebra.ofId F ℂ)
  refine jetModelSlope_uniformization D E e pos card j L π ker coord surj r
    (WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId F ℂ)) ?_
  intro P hp a
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases a <;> rfl

end Q484.CrystalFull
