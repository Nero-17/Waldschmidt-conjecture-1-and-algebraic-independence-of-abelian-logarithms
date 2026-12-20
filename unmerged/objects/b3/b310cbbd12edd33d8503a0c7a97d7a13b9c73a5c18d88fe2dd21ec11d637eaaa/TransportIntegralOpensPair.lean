import Q484.CrystalFull.TransportSourceOverlap
namespace Q484.Crystal
universe u
variable {O M : Type u} [CommRing O] [Field M] [Algebra O M]
set_option maxHeartbeats 1600000
theorem transport_integral_pair_coprime {A : Type u} [CommRing A] [Algebra O A]
    (i : A →ₐ[O] M) (hi : Function.Injective i) (R : Subalgebra O M) (ri : i.range = R)
    (a b : A) (x y : R) (hx : i a = x.val) (hy : i b = y.val) (cp : IsCoprime x y) :
    IsCoprime a b := by
  obtain ⟨r,s,h⟩ := cp
  obtain ⟨r',hr'⟩ := show r.val ∈ i.range from by rw [ri]; exact r.property
  obtain ⟨s',hs'⟩ := show s.val ∈ i.range from by rw [ri]; exact s.property
  change i r' = r.val at hr'
  change i s' = s.val at hs'
  refine ⟨r',s',hi ?_⟩
  rw [map_add,map_mul,map_mul,hr',hs',hx,hy,map_one]
  exact congrArg Subtype.val h

theorem transport_integral_opens_pair (W : WeierstrassCurve.Affine O)
    (i : W.CoordinateRing →ₐ[O] M) (g : pdInfinityRing W →ₐ[O] M)
    (f : pdAffineIntersection W →ₐ[O] M)
    (hi : Function.Injective i) (hg : Function.Injective g) (hf : Function.Injective f)
    (ia : ∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x)
    (ib : ∀ x, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = g x)
    (R S : Subalgebra O M) (ri : i.range = R) (rg : g.range = S)
    (a e d : R) (z b : S) (n : ℕ)
    (ha : i (traceFrobY W) = a.val) (hz : g (traceFrobZ W) = z.val)
    (hc : IsCoprime (a*e) d) (hp : IsCoprime z b)
    (eq : b.val = e.val^3 * z.val^n) :
    ∃ (B : pdInfinityRing W) (E D : W.CoordinateRing),
      g B = b.val ∧ i E = e.val ∧ i D = d.val ∧
      IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * E) D ∧
      traceTransportOverlapMap W B =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) E)^3 * traceTransportOverlapMap W (traceFrobZ W)^n := by
  obtain ⟨B,hB⟩ := show b.val ∈ g.range from by rw [rg]; exact b.property
  obtain ⟨E,hE⟩ := show e.val ∈ i.range from by rw [ri]; exact e.property
  obtain ⟨D,hD⟩ := show d.val ∈ i.range from by rw [ri]; exact d.property
  change g B = b.val at hB
  change i E = e.val at hE
  change i D = d.val at hD
  refine ⟨B,E,D,hB,hE,hD,transport_integral_pair_coprime g hg S rg _ _ z b hz hB hp,
    transport_integral_pair_coprime i hi R ri _ _ (a*e) d (by rw [map_mul,ha,hE]; rfl) hD hc, hf ?_⟩
  change f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) B) =
    f (_ * (algebraMap (pdInfinityRing W) (pdAffineIntersection W) (traceFrobZ W))^n)
  rw [map_mul,ib,map_pow,ia,map_pow,ib,hB,hE,hz,eq]

#print axioms transport_integral_opens_pair
end Q484.Crystal
