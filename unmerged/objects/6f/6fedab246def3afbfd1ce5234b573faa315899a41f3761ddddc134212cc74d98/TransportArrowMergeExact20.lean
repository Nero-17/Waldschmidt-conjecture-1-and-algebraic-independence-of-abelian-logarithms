import Q484.Crystal.KahlerLocal
namespace Q484.Crystal
open KaehlerDifferential
universe u

theorem arrowMergeExact20 (R : Type u) [CommRing R]
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A B] [Algebra A C]
    [IsScalarTower R A B] [IsScalarTower R A C]
    (a b : A) (hab : IsCoprime a b) [IsLocalization.Away a B] [IsLocalization.Away b C]
    (u : Ω[A⁄R]) (z : A)
    (hx : KaehlerDifferential.map R R A B u = D R B (algebraMap A B z))
    (hy : KaehlerDifferential.map R R A C u = D R C (algebraMap A C z)) :
    u = D R A z := by
  have hx' : KaehlerDifferential.map R R A B u = KaehlerDifferential.map R R A B (D R A z) := by rw [KaehlerDifferential.map_D,hx]
  have hy' : KaehlerDifferential.map R R A C u = KaehlerDifferential.map R R A C (D R A z) := by rw [KaehlerDifferential.map_D,hy]
  obtain ⟨⟨_, i, rfl⟩, hi⟩ :=
    (IsLocalizedModule.eq_iff_exists (.powers a) (KaehlerDifferential.map R R A B)).mp hx'
  obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
    (IsLocalizedModule.eq_iff_exists (.powers b) (KaehlerDifferential.map R R A C)).mp hy'
  obtain ⟨p,q,eq⟩ := (show IsCoprime (a^i) (b^j) from hab.pow)
  simp only [Submonoid.smul_def] at hi hj
  have combine (w : Ω[A⁄R]) : p • (a^i • w) + q • (b^j • w) = w := by
    rw [← mul_smul,← mul_smul,← add_smul,eq,one_smul]
  exact (combine u).symm.trans
    ((congrArg₂ (· + ·) (congrArg (p • ·) hi) (congrArg (q • ·) hj)).trans
      (combine _))
#print axioms arrowMergeExact20
end Q484.Crystal

