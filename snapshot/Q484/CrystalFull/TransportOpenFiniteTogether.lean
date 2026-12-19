import Q484.CrystalFull.TransportOpenFiniteSide
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency true
variable {O M F : Type u} [CommRing O] [IsDomain O] [Field M] [Field F] [Algebra O M] [Algebra O F] [Algebra F K] [Algebra k F] [IsScalarTower k F K]
variable {M₂ : Type u} [Field M₂] [Algebra O M₂]


theorem transport_reference_open_together (s t : K) (ht : t ≠ 0) (h : ℕ)
    (A : Subring O) [Algebra A k]
    (W : WeierstrassCurve.Affine A)
    (U : WeierstrassCurve.Affine O)
    (m : U.CoordinateRing →ₐ[O] M) (n : pdInfinityRing U →ₐ[O] M)
    (p : (U.map (algebraMap O F)).CoordinateRing →ₐ[F] K)
    (q : pdInfinityRing (U.map (algebraMap O F)) →ₐ[F] K)
    (x y : M)
    (hm : Function.Injective m) (hp : Function.Injective p)
    (hy : y ≠ 0)
    (mx : m (traceFrobX U) = x) (my : m (traceFrobY U) = y)
    (nt : n (traceFrobT U) = x/y) (nz : n (traceFrobZ U) = y⁻¹)
    (px : p (traceFrobX (U.map (algebraMap O F))) = s)
    (py : p (traceFrobY (U.map (algebraMap O F))) = t)
    (qt : q (traceFrobT (U.map (algebraMap O F))) = s/t)
    (qz : q (traceFrobZ (U.map (algebraMap O F))) = t⁻¹)
    (hw : W.map (algebraMap A O) = U)
    (hc : ∀ r : A, algebraMap O F (r:O) = algebraMap k F (algebraMap A k r))
    (A₂ : Subring O) [Algebra A₂ k]
    (W₂ : WeierstrassCurve.Affine A₂)
    (U₂ : WeierstrassCurve.Affine O)
    (m₂ : U₂.CoordinateRing →ₐ[O] M₂) (n₂ : pdInfinityRing U₂ →ₐ[O] M₂)
    (p₂ : (U₂.map (algebraMap O F)).CoordinateRing →ₐ[F] K)
    (q₂ : pdInfinityRing (U₂.map (algebraMap O F)) →ₐ[F] K)
    (x₂ y₂ : M₂)
    (hm₂ : Function.Injective m₂) (hp₂ : Function.Injective p₂)
    (hy₂ : y₂ ≠ 0)
    (mx₂ : m₂ (traceFrobX U₂) = x₂) (my₂ : m₂ (traceFrobY U₂) = y₂)
    (nt₂ : n₂ (traceFrobT U₂) = x₂/y₂) (nz₂ : n₂ (traceFrobZ U₂) = y₂⁻¹)
    (px₂ : p₂ (traceFrobX (U₂.map (algebraMap O F))) = s)
    (py₂ : p₂ (traceFrobY (U₂.map (algebraMap O F))) = t)
    (qt₂ : q₂ (traceFrobT (U₂.map (algebraMap O F))) = s/t)
    (qz₂ : q₂ (traceFrobZ (U₂.map (algebraMap O F))) = t⁻¹)
    (hw₂ : W₂.map (algebraMap A₂ O) = U₂)
    (hc₂ : ∀ r : A₂, algebraMap O F (r:O) = algebraMap k F (algebraMap A₂ k r))
    (eq : W.map (algebraMap A k) = W₂.map (algebraMap A₂ k)) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    ∀ (f : R →+* Algebra.adjoin F ({s,t} : Set K))
      (g : S →+* Algebra.adjoin F ({s/t,t⁻¹} : Set K)),
      (∀ (a : R) c, (a:M) = m c → (f a : K) = p ((traceCurveExtension U F).affine c)) →
      (∀ (b : S) c, (b:M) = n c → (g b : K) = q ((traceCurveExtension U F).infinity c)) →
      ∀ (B : S) (E D : R) (P Q : M) ,
      TransportReferenceIntegral A x y P Q D.val E.val B.val h →
    let R₂ := Algebra.adjoin O ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin O ({x₂/y₂,y₂⁻¹} : Set M₂)
    ∀ (f₂ : R₂ →+* Algebra.adjoin F ({s,t} : Set K))
      (g₂ : S₂ →+* Algebra.adjoin F ({s/t,t⁻¹} : Set K)),
      (∀ (a₂ : R₂) c, (a₂:M₂) = m₂ c → (f₂ a₂ : K) = p₂ ((traceCurveExtension U₂ F).affine c)) →
      (∀ (b₂ : S₂) c, (b₂:M₂) = n₂ c → (g₂ b₂ : K) = q₂ ((traceCurveExtension U₂ F).infinity c)) →
      ∀ (B₂ : S₂) (E₂ D₂ : R₂) (P₂ Q₂ : M₂) ,
      TransportReferenceIntegral A₂ x₂ y₂ P₂ Q₂ D₂.val E₂.val B₂.val h →
      g B = g₂ B₂ → f E = f₂ E₂ → f D = f₂ D₂ →
      ∃ (b : pdInfinityRing W) (e d : W.CoordinateRing)
        (b₂ : pdInfinityRing W₂) (e₂ d₂ : W₂.CoordinateRing),
      (∃ (u : W.CoordinateRing →ₐ[A] M) (v : pdInfinityRing W →ₐ[A] M)
        (w : pdAffineIntersection W →ₐ[A] M),
      Function.Injective u ∧ Function.Injective v ∧ Function.Injective w ∧
      (∀ a, w (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = u a) ∧
      (∀ a, w (algebraMap (pdInfinityRing W) (pdAffineIntersection W) a) = v a) ∧
      u (traceFrobX W) = x ∧ u (traceFrobY W) = y ∧
      v (traceFrobT W) = x/y ∧ v (traceFrobZ W) = y⁻¹ ∧

      v b = B.val ∧ u e = E.val ∧ u d = D.val ∧
      IsCoprime (traceFrobZ W) b ∧ IsCoprime (traceFrobY W * e) d ∧
      traceTransportOverlapMap W b =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) e)^3 * traceTransportOverlapMap W (traceFrobZ W)^h) ∧
      (∃ (u₂ : W₂.CoordinateRing →ₐ[A₂] M₂) (v₂ : pdInfinityRing W₂ →ₐ[A₂] M₂)
        (w₂ : pdAffineIntersection W₂ →ₐ[A₂] M₂),
      Function.Injective u₂ ∧ Function.Injective v₂ ∧ Function.Injective w₂ ∧
      (∀ a₂, w₂ (algebraMap W₂.CoordinateRing (pdAffineIntersection W₂) a₂) = u₂ a₂) ∧
      (∀ a₂, w₂ (algebraMap (pdInfinityRing W₂) (pdAffineIntersection W₂) a₂) = v₂ a₂) ∧
      u₂ (traceFrobX W₂) = x₂ ∧ u₂ (traceFrobY W₂) = y₂ ∧
      v₂ (traceFrobT W₂) = x₂/y₂ ∧ v₂ (traceFrobZ W₂) = y₂⁻¹ ∧

      v₂ b₂ = B₂.val ∧ u₂ e₂ = E₂.val ∧ u₂ d₂ = D₂.val ∧
      IsCoprime (traceFrobZ W₂) b₂ ∧ IsCoprime (traceFrobY W₂ * e₂) d₂ ∧
      traceTransportOverlapMap W₂ b₂ =
        (algebraMap W₂.CoordinateRing (pdAffineIntersection W₂) e₂)^3 * traceTransportOverlapMap W₂ (traceFrobZ W₂)^h) ∧
      HEq ((traceCurveExtension W k).infinity b) ((traceCurveExtension W₂ k).infinity b₂) ∧
      HEq ((traceCurveExtension W k).affine e) ((traceCurveExtension W₂ k).affine e₂) ∧
      HEq ((traceCurveExtension W k).affine d) ((traceCurveExtension W₂ k).affine d₂) := by
  intro R S f g ef eg B E D P Q a R₂ S₂ f₂ g₂ ef₂ eg₂ B₂ E₂ D₂ P₂ Q₂ a₂ gb fe fd
  obtain ⟨u,v,w,hu,hv,hwx,ia,ib,ux,uy,vt,vz,b,e,d,hb,he,hd,cb,ce,be,L⟩ :=
    transport_reference_open_side A W U m n p q x y s t hm hp hy ht mx my nt nz px py qt qz hw hc
      f g ef eg B E D P Q h a
  obtain ⟨u₂,v₂,w₂,hu₂,hv₂,hwx₂,ia₂,ib₂,ux₂,uy₂,vt₂,vz₂,b₂,e₂,d₂,hb₂,he₂,hd₂,cb₂,ce₂,be₂,L₂⟩ :=
    transport_reference_open_side A₂ W₂ U₂ m₂ n₂ p₂ q₂ x₂ y₂ s t hm₂ hp₂ hy₂ ht mx₂ my₂ nt₂ nz₂ px₂ py₂ qt₂ qz₂ hw₂ hc₂
      f₂ g₂ ef₂ eg₂ B₂ E₂ D₂ P₂ Q₂ h a₂
  refine ⟨b,e,d,b₂,e₂,d₂,⟨u,v,w,hu,hv,hwx,ia,ib,ux,uy,vt,vz,hb,he,hd,cb,ce,be⟩,⟨u₂,v₂,w₂,hu₂,hv₂,hwx₂,ia₂,ib₂,ux₂,uy₂,vt₂,vz₂,hb₂,he₂,hd₂,cb₂,ce₂,be₂⟩,?_⟩
  exact transport_open_read_both eq L L₂ (congrArg Subtype.val gb)
    (congrArg Subtype.val fe) (congrArg Subtype.val fd)

#print axioms transport_reference_open_together
end Q484.Crystal
