import Q484.CrystalFull.TransportOpenBezoutChart
namespace Q484.Crystal
universe u
variable {O k M K : Type u} [CommRing O] [Field k] [Algebra O k]
    [Field M] [Field K] [Algebra O M] [Algebra k K]
set_option maxHeartbeats 4800000
variable (W : WeierstrassCurve.Affine O)
local notation "V" => (W.map (algebraMap O k))
theorem transport_open_pair (sur : Function.Surjective (algebraMap O k))
    (I : Ideal O) (ker : RingHom.ker (algebraMap O k) ≤ I)
    (x y : M) (s t : K)
    (i : W.CoordinateRing →ₐ[O] M) (j : pdInfinityRing W →ₐ[O] M) (l : pdAffineIntersection W →ₐ[O] M)
    (hi : Function.Injective i) (hj : Function.Injective j) (hl : Function.Injective l)
    (la : ∀ a, l (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = i a)
    (lb : ∀ b, l (algebraMap (pdInfinityRing W) (pdAffineIntersection W) b) = j b)
    (_ix : i (traceFrobX W) = x) (iy : i (traceFrobY W) = y)
    (_jt : j (traceFrobT W) = x/y) (jz : j (traceFrobZ W) = y⁻¹)
    (ri : i.range = Algebra.adjoin O ({x,y} : Set M))
    (rj : j.range = Algebra.adjoin O ({x/y,y⁻¹} : Set M))
    (i' : (W.map (algebraMap O k)).CoordinateRing →ₐ[k] K) (j' : pdInfinityRing V →ₐ[k] K)
    (l' : pdAffineIntersection V →ₐ[k] K)
    (hi' : Function.Injective i') (hj' : Function.Injective j') (_hl' : Function.Injective l')
    (la' : ∀ a, l' (algebraMap (W.map (algebraMap O k)).CoordinateRing (pdAffineIntersection V) a) = i' a)
    (lb' : ∀ b, l' (algebraMap (pdInfinityRing V) (pdAffineIntersection V) b) = j' b)
    (ix' : i' (traceFrobX V) = s) (iy' : i' (traceFrobY V) = t)
    (jt' : j' (traceFrobT V) = s/t) (jz' : j' (traceFrobZ V) = t⁻¹)
    (ri' : i'.range = Algebra.adjoin k ({s,t} : Set K))
    (rj' : j'.range = Algebra.adjoin k ({s/t,t⁻¹} : Set K)) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    ∃ (f : R →+* Algebra.adjoin k ({s,t} : Set K))
      (g : S →+* Algebra.adjoin k ({s/t,t⁻¹} : Set K)),
      Function.Surjective f ∧ Function.Surjective g ∧ RingHom.ker f ≤ I.map (algebraMap O R) ∧
      RingHom.ker g ≤ I.map (algebraMap O S) ∧
      (∀ (a : R) c, (a:M) = i c → (f a : K) = i' ((traceCurveExtension W k).affine c)) ∧
      (∀ (b : S) c, (b:M) = j c → (g b : K) = j' ((traceCurveExtension W k).infinity c)) ∧
      (∀ (a : R), (a:M) = y → (f a : K) = t) ∧
      (∀ (b : S), (b:M) = y⁻¹ → (g b : K) = t⁻¹) ∧
      (∀ (n : ℕ) (a : R) (b : S), (a:M) = y^n*(b:M) → (f a : K) = t^n*(g b : K)) := by
  intro R S
  let P := traceCurveExtension W k
  obtain ⟨ha,hb⟩ := transport_reference_curve_kernel W I sur ker
  obtain ⟨f,sf,kf,ef⟩ := transport_open_chart sur I i i' P.affine hi hi' ha R ri
    (traceFrobX W) (traceFrobY W) _ ri' (by rw [P.x,P.y,ix',iy'])
  obtain ⟨g,sg,kg,eg⟩ := transport_open_chart sur I j j' P.infinity hj hj' hb S rj
    (traceFrobT W) (traceFrobZ W) _ rj' (by rw [P.t,P.z,jt',jz'])
  refine ⟨f,g,sf,sg,kf,kg,ef,eg,?_,?_,?_⟩
  · intro a h
    rw [ef a _ (h.trans iy.symm),P.y,iy']
  · intro b h
    rw [eg b _ (h.trans jz.symm),P.z,jz']
  intro n a b h
  obtain ⟨c,hc⟩ : (a:M) ∈ i.range := ri.symm ▸ a.property
  obtain ⟨d,hd⟩ : (b:M) ∈ j.range := rj.symm ▸ b.property
  change i c = (a:M) at hc
  change j d = (b:M) at hd
  have he : algebraMap W.CoordinateRing (pdAffineIntersection W) c =
      (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobY W))^n *
        traceTransportOverlapMap W d := by
    apply hl
    rw [map_mul,map_pow,la,la,iy,hc,h,← hd]
    exact congrArg (fun w => y^n*w) (lb d).symm
  have e := congrArg l' (congrArg P.both he)
  rw [map_mul,map_pow,P.left,P.left,P.right,P.y,map_mul,map_pow,la',la',iy'] at e
  rw [ef a c hc.symm,eg b d hd.symm,e]
  exact congrArg (fun w => t^n*w) (lb' _)
#print axioms transport_open_pair
end Q484.Crystal


