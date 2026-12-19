import Q484.CrystalFull.JetLabelHenselBoth

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height IsLocalRing Polynomial WeierstrassCurve.Affine

variable {A F : Type} [CommRing A] [IsLocalRing A] [Field F]
    [DecidableEq (ResidueField A)] [DecidableEq F]
    (ι : A →+* F) (E : WeierstrassCurve F) (D : WeierstrassCurve (ResidueField A)) (N : ℕ)

/-- One standard étale neighbourhood for each nonzero special point. The
generic clause describes the chart on its open set without asserting any root. -/
def JetModelSourceCharts : Prop :=
  ∀ T : D.toAffine.Point, N • T = 0 → T ≠ 0 →
    ∃ (f d g h : A[X]) (t : ResidueField A),
      f.Monic ∧ f.eval₂ (residue A) t = 0 ∧ f.derivative.eval₂ (residue A) t ≠ 0 ∧
      d.eval₂ (residue A) t ≠ 0 ∧
      g.eval₂ (residue A) t / d.eval₂ (residue A) t = affineCoords D.toAffine T false ∧
      h.eval₂ (residue A) t / d.eval₂ (residue A) t = affineCoords D.toAffine T true ∧
      ∀ z : F, f.eval₂ ι z = 0 → d.eval₂ ι z ≠ 0 →
        ∃ p : E.toAffine.Nonsingular (g.eval₂ ι z / d.eval₂ ι z) (h.eval₂ ι z / d.eval₂ ι z),
          N • (Point.some _ _ p : E.toAffine.Point) = 0

theorem jetModelSourceRatio (d g : A[X]) (a : A) (hd : IsUnit (d.eval a)) :
    ∃ b : A, ∀ {L : Type} [Field L] (j : A →+* L),
      j b = g.eval₂ j (j a) / d.eval₂ j (j a) := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hd
  refine ⟨g.eval a * u,?_⟩
  intro L _ j
  rw [eval₂_at_apply,eval₂_at_apply,map_mul]
  have he : j (d.eval a) * j u = 1 := by rw [← map_mul,hu,map_one]
  apply (eq_div_iff (left_ne_zero_of_mul_eq_one he)).mpr
  rw [mul_assoc,mul_comm (j u),he,mul_one]

variable [HenselianRing A (maximalIdeal A)] (r : E.toAffine.Point → D.toAffine.Point)
    (hr : TracePointResidue ι (residue A) E D r)

include hr in
theorem jetModelSourceLift (chart : JetModelSourceCharts ι E D N)
    (T : D.toAffine.Point) (ht : N • T = 0) :
    ∃ P : E.toAffine.Point, N • P = 0 ∧ r P = T := by
  by_cases nt : T = 0
  · exact ⟨0,by simp,hr.origin.trans nt.symm⟩
  obtain ⟨f,d,g,h,t,m,zero,der,den,hx,hy,curve⟩ := chart T ht nt
  obtain ⟨a,ha,ra⟩ := jetLabelSimpleRoot f m t zero der
  subst t
  have hd : IsUnit (d.eval a) := (residue_ne_zero_iff_isUnit _).mp (by
    rw [eval₂_at_apply] at den
    exact den)
  obtain ⟨b,hb⟩ := jetModelSourceRatio d g a hd
  obtain ⟨c,hc⟩ := jetModelSourceRatio d h a hd
  have ex := curve (ι a) (by rw [eval₂_at_apply,ha,map_zero])
    (by rw [eval₂_at_apply]; exact (hd.map ι).ne_zero)
  rw [← hb ι,← hc ι] at ex
  obtain ⟨p,hp⟩ := ex
  obtain ⟨_,e⟩ := hr.integral b c p
  refine ⟨_,hp,e.trans ?_⟩
  cases T with
  | zero => exact (nt rfl).elim
  | some x y hxy =>
    rw [Point.some.injEq]
    exact ⟨(hb (residue A)).trans hx,(hc (residue A)).trans hy⟩

include hr in
theorem jetModelSourceCard (W : WeierstrassCurve A)
    (source : E = W.map ι) (special : D = W.map (residue A))
    (unit : IsUnit (N:A)) (add : JetLabelAdd N r)
    (aux : JetLabelFiniteAux E D r N)
    (card : Nat.card {T : D.toAffine.Point // N • T = 0} = N^2)
    (chart : JetModelSourceCharts ι E D N) :
    Nat.card {P : E.toAffine.Point // N • P = 0} = N^2 := by
  have inj := jetLabelFiniteInj E D r N W ι (residue A)
    (fun z => (residue_ne_zero_iff_isUnit z).mp) source special hr unit aux add
  have surj : Function.Surjective (add.torsion (dvd_refl N)) := by
    intro T
    obtain ⟨P,hP,hT⟩ := jetModelSourceLift ι E D N r hr chart T.val T.property
    exact ⟨⟨P,hP⟩,Subtype.ext hT⟩
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨inj,surj⟩)).trans card

include hr in
theorem jetModelSourceCardSmall [E.IsElliptic] (W : WeierstrassCurve A)
    (source : E = W.map ι) (special : D = W.map (residue A))
    (unit : IsUnit (N:A)) (add : JetLabelAdd N r)
    (small : (3 ∣ N ∧ IsUnit (3:A) ∧
      Nat.card {P : D.toAffine.Point // (3:ℕ) • P = 0} = 3^2) ∨
      (4 ∣ N ∧ IsUnit (4:A) ∧ Nat.card {P : D.toAffine.Point // (4:ℕ) • P = 0} = 4^2 ∧
        Nat.card {P : D.toAffine.Point // (2:ℕ) • P = 0} = 2^2))
    (card : Nat.card {T : D.toAffine.Point // N • T = 0} = N^2)
    (chart : JetModelSourceCharts ι E D N) :
    Nat.card {P : E.toAffine.Point // N • P = 0} = N^2 := by
  refine jetModelSourceCard ι E D N r hr W source special unit add ?_ card chart
  rcases small with ⟨d,u,c⟩ | ⟨d,u,c,c₂⟩
  · exact jetLabelThree W ι E D source special r hr d u c
  · exact jetLabelFour W ι E D source special r hr d u c c₂

end Q484.CrystalFull
