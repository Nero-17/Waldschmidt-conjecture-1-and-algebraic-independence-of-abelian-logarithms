import Q484.CrystalFull.TransportOpenVerticalRange
namespace Q484.Crystal
universe u
variable {O k M K : Type u} [CommRing O] [IsDomain O] [Field k] [Algebra O k]
    [Field M] [Field K] [Algebra O M] [Algebra k K]
set_option maxHeartbeats 4800000
variable (W : WeierstrassCurve.Affine O)
local notation "V" => (W.map (algebraMap O k))
theorem transport_open_vertical_arm {F : Type u} [Field F] [Algebra F M]
(sur : Function.Surjective (algebraMap O k))
    (I : Ideal O) (ker : RingHom.ker (algebraMap O k) ≤ I)
    (x y : M) (s t : K) (ny : y ≠ 0) (nt : t ≠ 0)
    (i : W.CoordinateRing →ₐ[O] M) (j : pdInfinityRing W →ₐ[O] M) (l : pdAffineIntersection W →ₐ[O] M)
    (hi : Function.Injective i) (hj : Function.Injective j) (hl : Function.Injective l)
    (la : ∀ a, l (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = i a)
    (lb : ∀ b, l (algebraMap (pdInfinityRing W) (pdAffineIntersection W) b) = j b)
    (ix : i (traceFrobX W) = x) (iy : i (traceFrobY W) = y)
    (jt : j (traceFrobT W) = x/y) (jz : j (traceFrobZ W) = y⁻¹)
    (ri : i.range = Algebra.adjoin O ({x,y} : Set M))
    (rj : j.range = Algebra.adjoin O ({x/y,y⁻¹} : Set M))
    (i' : (W.map (algebraMap O k)).CoordinateRing →ₐ[k] K) (j' : pdInfinityRing V →ₐ[k] K)
    (l' : pdAffineIntersection V →ₐ[k] K)
    (hi' : Function.Injective i') (hj' : Function.Injective j') (hl' : Function.Injective l')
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
      (∀ a : O, (f (algebraMap O R a) : K) = algebraMap k K (algebraMap O k a)) ∧
      (∀ (a : R), (a:M) = x → (f a : K) = s) ∧
      (∀ (a : R), (a:M) = y → (f a : K) = t) ∧
      (∀ (b : S), (b:M) = y⁻¹ → (g b : K) = t⁻¹) ∧
      (∀ (n : ℕ) (a : R) (b : S), (a:M) = y^n*(b:M) → (f a : K) = t^n*(g b : K)) ∧
      ∀ {l : Type u} [Field l] [Algebra l k] [Algebra l K] [IsScalarTower l k K]
        (A : Subring O) [Algebra A l] (X : WeierstrassCurve.Affine A),
        X.map (algebraMap A O) = W →
        (∀ r : A, algebraMap O k (r:O) = algebraMap l k (algebraMap A l r)) →
        ∀ (B : S) (E D : R) (p : M →ₐ[F] M) (h : ℕ),
        TransportReferenceIntegral A x y (p x) (p y) D.val E.val B.val h →
        ∃ (b : pdInfinityRing X) (e d : X.CoordinateRing),
        IsCoprime (traceFrobZ X) b ∧ IsCoprime (traceFrobY X * e) d ∧
        traceTransportOverlapMap X b =
          (algebraMap X.CoordinateRing (pdAffineIntersection X) e)^3 * traceTransportOverlapMap X (traceFrobZ X)^h ∧
        transportOpenRead (X.map (algebraMap A l)) s t (g B : K) (f E : K) (f D : K)
          ((traceCurveExtension X l).infinity b) ((traceCurveExtension X l).affine e)
          ((traceCurveExtension X l).affine d) ∧
        (∃ (u : X.CoordinateRing →ₐ[A] M) (v : pdInfinityRing X →ₐ[A] M)
          (w : pdAffineIntersection X →ₐ[A] M),
          (∀ a, w (algebraMap X.CoordinateRing (pdAffineIntersection X) a) = u a) ∧
          u (traceFrobX X) = x ∧ u (traceFrobY X) = y ∧
          v (traceFrobT X) = x/y ∧ v (traceFrobZ X) = y⁻¹ ∧
          TransportReferenceIntegral A x y (p x) (p y) (u d) (u e) (v b) h) := by
  intro R S
  obtain ⟨f,g,sf,sg,kf,kg,ef,eg,fy,gz,compat⟩ := transport_open_pair W sur I ker x y s t
    i j l hi hj hl la lb ix iy jt jz ri rj i' j' l' hi' hj' hl' la' lb' ix' iy' jt' jz' ri' rj'
  refine ⟨f,g,sf,sg,kf,kg,?_,?_,fy,gz,compat,?_⟩
  · intro a
    rw [ef _ (algebraMap O W.CoordinateRing a) (i.commutes a).symm,AlgHom.commutes,
      IsScalarTower.algebraMap_apply O k (W.map (algebraMap O k)).CoordinateRing,i'.commutes]
  · intro a ha
    rw [ef a _ (ha.trans ix.symm),(traceCurveExtension W k).x,ix']
  intro l₀ _ _ _ _ A _ X hw hc B E D p h given
  obtain ⟨u,v,w,_,_,_,ia,_,ux,uy,vt,vz,b,e,d,hb,he,hd,cp,cd,ov,read⟩ :=
    transport_reference_open_side A X W i j i' j' x y s t hi hi' ny nt ix iy jt jz ix' iy' jt' jz'
      hw hc f g ef eg B E D (p x) (p y) h given
  refine ⟨b,e,d,cp,cd,ov,read,u,v,w,ia,ux,uy,vt,vz,?_⟩
  rw [hd,he,hb]
  exact given
#print axioms transport_open_vertical_arm
end Q484.Crystal
