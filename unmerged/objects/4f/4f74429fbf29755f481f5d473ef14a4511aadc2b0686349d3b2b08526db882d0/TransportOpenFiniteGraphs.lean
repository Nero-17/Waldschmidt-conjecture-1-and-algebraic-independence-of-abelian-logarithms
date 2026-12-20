import Q484.CrystalFull.TransportOpenFiniteTogether
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency true
variable {O M F : Type u} [CommRing O] [IsDomain O] [Field M] [Field F] [Algebra O M] [Algebra O F] [Algebra F K] [Algebra k F] [IsScalarTower k F K]
variable {M₂ : Type u} [Field M₂] [Algebra O M₂]


theorem transport_reference_open_graphs {L : Type u} [Field L] [Algebra L M] [Algebra L M₂] (p₀ : M →ₐ[L] M) (p₁ : M₂ →ₐ[L] M₂)
    (s t : K) (ht : t ≠ 0) (h : ℕ)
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
      ∀ (B : S) (E D : R),
      TransportReferenceIntegral A x y (p₀ x) (p₀ y) D.val E.val B.val h →
    let R₂ := Algebra.adjoin O ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin O ({x₂/y₂,y₂⁻¹} : Set M₂)
    ∀ (f₂ : R₂ →+* Algebra.adjoin F ({s,t} : Set K))
      (g₂ : S₂ →+* Algebra.adjoin F ({s/t,t⁻¹} : Set K)),
      (∀ (a₂ : R₂) c, (a₂:M₂) = m₂ c → (f₂ a₂ : K) = p₂ ((traceCurveExtension U₂ F).affine c)) →
      (∀ (b₂ : S₂) c, (b₂:M₂) = n₂ c → (g₂ b₂ : K) = q₂ ((traceCurveExtension U₂ F).infinity c)) →
      ∀ (B₂ : S₂) (E₂ D₂ : R₂),
      TransportReferenceIntegral A₂ x₂ y₂ (p₁ x₂) (p₁ y₂) D₂.val E₂.val B₂.val h →
      g B = g₂ B₂ → f E = f₂ E₂ → f D = f₂ D₂ →
      ∃ (b : pdInfinityRing W) (e d : W.CoordinateRing)
        (b₂ : pdInfinityRing W₂) (e₂ d₂ : W₂.CoordinateRing),
      IsCoprime (traceFrobZ W) b ∧ IsCoprime (traceFrobY W * e) d ∧
      traceTransportOverlapMap W b =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) e)^3 * traceTransportOverlapMap W (traceFrobZ W)^h ∧
      IsCoprime (traceFrobZ W₂) b₂ ∧ IsCoprime (traceFrobY W₂ * e₂) d₂ ∧
      traceTransportOverlapMap W₂ b₂ =
        (algebraMap W₂.CoordinateRing (pdAffineIntersection W₂) e₂)^3 * traceTransportOverlapMap W₂ (traceFrobZ W₂)^h ∧
      HEq ((traceCurveExtension W k).infinity b) ((traceCurveExtension W₂ k).infinity b₂) ∧
      HEq ((traceCurveExtension W k).affine e) ((traceCurveExtension W₂ k).affine e₂) ∧
      HEq ((traceCurveExtension W k).affine d) ((traceCurveExtension W₂ k).affine d₂) ∧
      (∃ (i : W.CoordinateRing →ₐ[A] M) (v : pdInfinityRing W →ₐ[A] M)
        (j : pdAffineIntersection W →ₐ[A] M),
        (∀ a, j (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = i a) ∧
        i (traceFrobX W) = x ∧ i (traceFrobY W) = y ∧
        v (traceFrobT W) = x/y ∧ v (traceFrobZ W) = y⁻¹ ∧
        TransportReferenceIntegral A x y (p₀ x) (p₀ y) (i d) (i e) (v b) h) ∧
      (∃ (i : W₂.CoordinateRing →ₐ[A₂] M₂) (v : pdInfinityRing W₂ →ₐ[A₂] M₂)
        (j : pdAffineIntersection W₂ →ₐ[A₂] M₂),
        (∀ a, j (algebraMap W₂.CoordinateRing (pdAffineIntersection W₂) a) = i a) ∧
        i (traceFrobX W₂) = x₂ ∧ i (traceFrobY W₂) = y₂ ∧
        v (traceFrobT W₂) = x₂/y₂ ∧ v (traceFrobZ W₂) = y₂⁻¹ ∧
        TransportReferenceIntegral A₂ x₂ y₂ (p₁ x₂) (p₁ y₂) (i d₂) (i e₂) (v b₂) h) := by
  intro R S f g ef eg B E D a R₂ S₂ f₂ g₂ ef₂ eg₂ B₂ E₂ D₂ a₂ gb fe fd
  obtain ⟨b,e,d,b₂,e₂,d₂,G₀,G₂,hb,he,hd⟩ :=
    transport_reference_open_together s t ht h A W U m n p q x y hm hp hy mx my nt nz px py qt qz hw hc
      A₂ W₂ U₂ m₂ n₂ p₂ q₂ x₂ y₂ hm₂ hp₂ hy₂ mx₂ my₂ nt₂ nz₂ px₂ py₂ qt₂ qz₂ hw₂ hc₂ eq
      f g ef eg B E D (p₀ x) (p₀ y) a f₂ g₂ ef₂ eg₂ B₂ E₂ D₂ (p₁ x₂) (p₁ y₂) a₂ gb fe fd
  obtain ⟨i,v,j,_,_,_,ia,_,ix,iy,vt,vz,rb,re,rd,cp,cd,ov⟩ := G₀
  obtain ⟨i₂,v₂,j₂,_,_,_,ia₂,_,ix₂,iy₂,vt₂,vz₂,rb₂,re₂,rd₂,cp₂,cd₂,ov₂⟩ := G₂
  refine ⟨b,e,d,b₂,e₂,d₂,cp,cd,ov,cp₂,cd₂,ov₂,hb,he,hd,
    ⟨i,v,j,ia,ix,iy,vt,vz,?_⟩,⟨i₂,v₂,j₂,ia₂,ix₂,iy₂,vt₂,vz₂,?_⟩⟩
  · rw [rd,re,rb]; exact a
  · rw [rd₂,re₂,rb₂]; exact a₂
#print axioms transport_reference_open_graphs
end Q484.Crystal
