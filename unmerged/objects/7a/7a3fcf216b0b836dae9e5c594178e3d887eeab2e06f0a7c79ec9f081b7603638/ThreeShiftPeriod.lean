import Q484.MixedSlots.ThreeShiftLattice

namespace Q484.MixedSlots
open Q484.JointCrystal Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 1200000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E₀ E : WeierstrassCurve.Affine K}

/-- Milne EC III.3.3 supplies the linear lift for the analytic uniformizations.
The columns below are then forced, simultaneously at every torsion level. -/
theorem threeShiftPeriod (d₀ : CurveBetti E₀ L) (d : CurveBetti E L)
    (q : Point (E₀.baseChange L) →+ Point (E.baseChange L))
    (onto : Function.Surjective q) (c : ℂ)
    (hexp : ∀ x z, complexPointEmbedding E₀ L x = d₀.exp z →
      complexPointEmbedding E L (q x) = d.exp (c*z)) :
    c ≠ 0 ∧ ∃ B : Mat2 ℤ, B.det ≠ 0 ∧
      (∀ x y : ℤ, c * d₀.Λ (x,y) =
        d.Λ (B 0 0*x + B 0 1*y, B 1 0*x + B 1 1*y)) ∧
      ∀ (N : ℕ) (hn : N ≠ 0), threeBettiMatrix d₀ d N hn q =
        B.map (Int.castRingHom (ZMod N)) := by
  have hc : c ≠ 0 := by
    intro h
    let t := d.basis 2 (by decide)
    let a := t.symm (1,0)
    obtain ⟨x,hx⟩ := onto a.val
    obtain ⟨z,hz⟩ := d₀.hexp (complexPointEmbedding E₀ L x)
    have hz' := hexp x z hz.symm
    rw [hx,h,zero_mul,map_zero] at hz'
    have ha : a = 0 := Subtype.ext (complexPointEmbedding_injective E L
      (hz'.trans (map_zero _).symm))
    have he : t a = (1,0) := t.apply_symm_apply _
    rw [ha,map_zero] at he
    exact zero_ne_one (congrArg Prod.fst he)
  have period (z : ℤ × ℤ) : ∃ w, d.Λ w = c * d₀.Λ z := by
    apply (d.exactness _).mp
    have hz : d₀.exp (d₀.Λ z) = 0 := (d₀.exactness _).mpr ⟨z,rfl⟩
    exact (hexp 0 _ ((map_zero _).trans hz.symm)).symm.trans (by simp)
  obtain ⟨⟨a,b⟩,h₁⟩ := period (1,0)
  obtain ⟨⟨s,t⟩,h₂⟩ := period (0,1)
  let B : Mat2 ℤ := !![a,s;b,t]
  have hB (x y : ℤ) : c * d₀.Λ (x,y) = d.Λ (a*x+s*y,b*x+t*y) := by
    have hs : (x,y) = x • ((1,0) : ℤ × ℤ) + y • ((0,1) : ℤ × ℤ) := by
      ext <;> simp
    have ht : (a*x+s*y,b*x+t*y) = x • (a,b) + y • (s,t) := by
      ext <;> simp [mul_comm]
    rw [ht,map_add,map_zsmul,map_zsmul,h₁,h₂,hs,map_add,map_zsmul,map_zsmul,
      mul_add,mul_smul_comm,mul_smul_comm]
  have hn (x y : ℤ) (hx : a*x+s*y = 0) (hy : b*x+t*y = 0) : (x,y) = (0,0) := by
    apply d₀.hinj
    apply mul_left_cancel₀ hc
    rw [hB,hx,hy,show ((0,0) : ℤ × ℤ) = 0 from rfl,map_zero,map_zero,mul_zero]
  have hd : B.det ≠ 0 := by
    intro hz
    have det : a*t-s*b = 0 := by simpa [B,Matrix.det_fin_two] using hz
    have h := hn t (-b) (by linear_combination det) (by ring)
    have g := hn (-s) a (by ring) (by linear_combination det)
    have ha : a = 0 := congrArg Prod.snd g
    have hb : b = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
    exact one_ne_zero (congrArg Prod.fst (hn 1 0 (by simp [ha]) (by simp [hb])))
  exact ⟨hc,B,hd,hB,three_betti_lattice d₀ d q c B hexp hB⟩

#print axioms threeShiftPeriod
end Q484.MixedSlots
