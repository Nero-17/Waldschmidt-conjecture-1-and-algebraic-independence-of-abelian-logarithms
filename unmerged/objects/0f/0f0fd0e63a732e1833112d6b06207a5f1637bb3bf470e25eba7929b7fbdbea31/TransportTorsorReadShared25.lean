import Q484.Crystal.ExceptionNeroFirstResidueReadCommon
import Q484.CrystalFull.TransportTorsorAffineRead25
namespace Q484.Crystal.NeroFirstCopy
universe u
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
theorem firstReadShared25 {O k K : Type u} [CommRing O] [Field k] [Field K]
    [Algebra O k] [Algebra k K] {ι : Type*} (a₀ : ι)
    (A : ι → WeierstrassCurve.Affine O) (Y : WeierstrassCurve.Affine k)
    (eq : ∀ a, (A a).map (algebraMap O k) = Y)
    (r : ∀ a, (A a).CoordinateRing →+* K) (t : ∀ a, pdInfinityRing (A a) →+* K)
    (i : Y.CoordinateRing →ₐ[k] K) (g : pdInfinityRing Y →ₐ[k] K)
    (hi : Function.Injective i) (hg : Function.Injective g)
    (hc : ∀ a x, r a (algebraMap O (A a).CoordinateRing x) = algebraMap k K (algebraMap O k x))
    (hc' : ∀ a x, t a (algebraMap O (pdInfinityRing (A a)) x) = algebraMap k K (algebraMap O k x))
    (hx : ∀ a, r a (traceFrobX (A a)) = i (traceFrobX Y))
    (hy : ∀ a, r a (traceFrobY (A a)) = i (traceFrobY Y))
    (ht : ∀ a, t a (traceFrobT (A a)) = g (traceFrobT Y))
    (hz : ∀ a, t a (traceFrobZ (A a)) = g (traceFrobZ Y))
    (b : ∀ a, pdInfinityRing (A a)) (e d : ∀ a, (A a).CoordinateRing)
    {M : ι → Type u}
    (aff : ∀ a, (A a).CoordinateRing → M a) (inf : ∀ a, pdInfinityRing (A a) → M a)
    (red : ∀ a, M a → K)
    (ra : ∀ a x, r a x = red a (aff a x))
    (ri : ∀ a x, t a x = red a (inf a x))
    (b₀ e₀ d₀ : ∀ a, M a)
    (hb : ∀ a, inf a (b a) = b₀ a)
    (he : ∀ a, aff a (e a) = e₀ a)
    (hd : ∀ a, aff a (d a) = d₀ a)
    (rb : ∀ a, red a (b₀ a) = red a₀ (b₀ a₀))
    (re : ∀ a, red a (e₀ a) = red a₀ (e₀ a₀))
    (rd : ∀ a, red a (d₀ a) = red a₀ (d₀ a₀)) :
    ∃ (B : pdInfinityRing Y) (E D : Y.CoordinateRing),
      (∀ a, HEq ((traceCurveExtension (A a) k).infinity (b a)) B) ∧
      (∀ a, HEq ((traceCurveExtension (A a) k).affine (e a)) E) ∧
      (∀ a, HEq ((traceCurveExtension (A a) k).affine (d a)) D) := by
  apply firstReadCommon a₀ A Y eq r t i g hi hg hc hc' hx hy ht hz b e d
  · intro a
    rw [ri,ri,hb,hb,rb a]
  · intro a
    rw [ra,ra,he,he,re a]
  · intro a
    rw [ra,ra,hd,hd,rd a]
#print axioms firstReadShared25

theorem firstReadLocalAffine25 {O k K U V : Type u} [CommRing O] [Field k] [Field K]
    [Algebra O k] [Algebra k K] [CommRing U] [CommRing V]
    (A : WeierstrassCurve.Affine O) (Y : WeierstrassCurve.Affine k)
    (eq : A.map (algebraMap O k) = Y)
    [Algebra A.CoordinateRing U] (d : A.CoordinateRing) [IsLocalization.Away d U]
    (g : U →+* V) (readV : V →+* K) (s : U →+* K) (i : Y.CoordinateRing →ₐ[k] K)
    (hc : ∀ a, s (algebraMap A.CoordinateRing U (algebraMap O A.CoordinateRing a)) =
      algebraMap k K (algebraMap O k a))
    (hx : s (algebraMap A.CoordinateRing U (traceFrobX A)) = i (traceFrobX Y))
    (hy : s (algebraMap A.CoordinateRing U (traceFrobY A)) = i (traceFrobY Y))
    (read : ∀ x y, HEq ((traceCurveExtension A k).affine x) y →
      readV (g (algebraMap A.CoordinateRing U x)) = i y) :
    ∀ x, readV (g x) = s x := by
  apply Q484.CrystalFull.torsorReadLocalUnique25 d id Function.surjective_id g readV s
  intro x
  obtain ⟨y,hy',h⟩ := firstReadAffine A Y eq (s.comp (algebraMap A.CoordinateRing U)) i hc hx hy x
  exact (read x y hy').trans h
#print axioms firstReadLocalAffine25
end Q484.Crystal.NeroFirstCopy
