import ZilberPink.Spectrum.Origin.Rebase
import ZilberPink.Spectrum.Products.Rigidity

/-!
# Products on the completed components

If the shifted gains are preserved separately, fixing a factor
gives an isometry. Rebase these isometries at the product of the
anchors. Either order of applying them gives the same point on
representatives with integrable tails. Density extends the
product and both isometries. See §B5 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Shifted
open UniformSpace
noncomputable section
variable {α X Y Z : Type*} {L : Ultrafilter α} [Lattice X] [Lattice Y] [Lattice Z]

structure CallProduct (T : Shifted L X) (S : Shifted L Y) (R : Shifted L Z) where
  map : X → Y → Z
  call_left : ∀ y x x' a, R.call (map x y) (map x' y) a = T.call x x' a
  call_right : ∀ x y y' a, R.call (map x y) (map x y') a = S.call y y' a

namespace CallProduct
variable {T : Shifted L X} {S : Shifted L Y} {R : Shifted L Z} (F : T.CallProduct S R)
    {O x x' : X} {P y : Y}

def left (y : Y) : T.CallMap R := ⟨fun x => F.map x y,F.call_left y⟩
def right (x : X) : S.CallMap R := ⟨F.map x,F.call_right x⟩

def tails (H : T.Tails O x) (K : S.Tails P y) : R.Tails (F.map O P) (F.map x y) :=
  ((F.left P).tails H).trans ((F.right x).tails K)

private def fixed (H : T.Tails O x) (P : Y) : S.Complete P → R.Complete (F.map O P) :=
  (F.right x).rebased ((F.left P).tails H)

private theorem fixed_isometry (H : T.Tails O x) (P : Y) : Isometry (F.fixed H P) :=
  (F.right x).rebased_isometry ((F.left P).tails H)

private theorem commute (H : T.Tails O x) (K : S.Tails P y) :
    F.fixed H P K.point = (F.left y).rebased ((F.right O).tails K) H.point := by
  rw [fixed,CallMap.rebased_point,CallMap.rebased_point]
  exact Tails.point_eq _ _

private theorem fixed_dist (H : T.Tails O x) (H' : T.Tails O x') (v : S.Complete P) :
    dist (F.fixed H P v) (F.fixed H' P v) = dist H.point H'.point := by
  letI := (S.volume P).metric
  have hd : DenseRange (S.includePoint P) := Completion.denseRange_coe
  refine hd.induction_on v (isClosed_eq ((F.fixed_isometry H P).continuous.dist
    (F.fixed_isometry H' P).continuous) continuous_const) fun z => ?_
  rw [← point_bounded,F.commute,F.commute]
  exact ((F.left z.val).rebased_isometry _).dist_eq _ _

variable (O P)

private def bounded (v : S.Complete P) (z : T.Bounded O) := F.fixed (T.tails_bounded O z) P v

private theorem bounded_isometry (v : S.Complete P) :
    letI := (T.volume O).metric
    Isometry (F.bounded O P v) := by
  letI := (T.volume O).metric
  refine Isometry.of_dist_eq fun z z' => ?_
  rw [bounded,bounded,fixed_dist,point_bounded,point_bounded]
  exact Completion.dist_eq z z'

def complete (u : T.Complete O) (v : S.Complete P) : R.Complete (F.map O P) :=
  letI := (T.volume O).metric
  Completion.extension (F.bounded O P v) u

theorem isometry_left (v : S.Complete P) : Isometry (fun u => F.complete O P u v) := by
  letI := (T.volume O).metric
  exact (F.bounded_isometry O P v).completion_extension

private theorem on_bounded (z : T.Bounded O) (v : S.Complete P) :
    F.complete O P (T.includePoint O z) v = F.fixed (T.tails_bounded O z) P v := by
  letI := (T.volume O).metric
  exact Completion.extension_coe (F.bounded_isometry O P v).uniformContinuous z

theorem isometry_right (u : T.Complete O) : Isometry (F.complete O P u) := by
  letI := (T.volume O).metric
  have hd : DenseRange (T.includePoint O) := Completion.denseRange_coe
  refine Isometry.of_dist_eq fun v v' => hd.induction_on u
    (isClosed_eq ((F.isometry_left O P v).continuous.dist (F.isometry_left O P v').continuous)
      continuous_const) fun z => ?_
  rw [on_bounded,on_bounded]
  exact (F.fixed_isometry _ P).dist_eq _ _

theorem product_half (u u' : T.Complete O) (v v' : S.Complete P) :
    F.complete O P ((T.midpoints O).half u u') ((S.midpoints P).half v v') =
      (R.midpoints (F.map O P)).half (F.complete O P u v) (F.complete O P u' v') :=
  Products.product_half _ _ _ _ (F.isometry_left O P) (F.isometry_right O P) u u' v v'

theorem product_diagonals (u u' : T.Complete O) (v v' : S.Complete P) :
    dist (F.complete O P u v) (F.complete O P u' v')^2 +
      dist (F.complete O P u v') (F.complete O P u' v)^2 = 2 * (dist u u'^2 + dist v v'^2) :=
  Products.product_diagonals (T.midpoints O) (S.midpoints P) (R.midpoints (F.map O P))
    _ (F.isometry_left O P) (F.isometry_right O P) u u' v v'

variable {O P}

theorem complete_point (H : T.Tails O x) (K : S.Tails P y) :
    F.complete O P H.point K.point = (F.tails H K).point := by
  letI := (T.volume O).metric
  have hd : DenseRange (T.includePoint O) := Completion.denseRange_coe
  have he : F.complete O P H.point K.point = (F.left y).rebased ((F.right O).tails K) H.point := by
    refine hd.induction_on H.point (isClosed_eq (F.isometry_left O P K.point).continuous
      ((F.left y).rebased_isometry _).continuous) fun z => ?_
    rw [on_bounded,F.commute,point_bounded]
  rw [he,← F.commute,fixed,CallMap.rebased_point]
  rfl

end CallProduct
end
end ZilberPink.Spectrum.Presentation.Shifted

/-!
## Comparing distances for different orders of the factors

Equality of the shifted gains on pairs determines the relative law
and its second moment. Separate continuity then suffices to compare
products on the completions, even in different target spaces.
See §B5 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Shifted
open Transport UniformSpace
noncomputable section
variable {α X Y Z : Type*} {L : Ultrafilter α} [Lattice X] [Lattice Y] [Lattice Z]
    {T : Shifted L X} {S : Shifted L Y} {R : Shifted L Z} {O : X} {P : Y} {A : Z}

theorem Tails.dist_of_call {x x' : X} {y y' : Y}
    (H : T.Tails O x) (H' : T.Tails O x') (K : S.Tails P y) (K' : S.Tails P y')
    (he : ∀ t, T.call x x' t = S.call y y' t) :
    dist H.point H'.point = dist K.point K'.point := by
  have h : (T.laws O).law H.point H'.point = (S.laws P).law K.point K'.point := by
    apply Law.ext_test
    intro t
    apply Asymptotic.const_injective (L : Filter α)
    rw [← Tails.call_eq,← Tails.call_eq,he]
  have hs := congrArg Law.second h
  rw [RelativeLaws.second,RelativeLaws.second] at hs
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hs

section
variable {W W' : Type*} [PseudoMetricSpace W] [PseudoMetricSpace W']

private theorem dist_ext {p p' : T.Complete O → W} {q q' : T.Complete O → W'}
    (hp : Continuous p) (hp' : Continuous p') (hq : Continuous q) (hq' : Continuous q')
    (he : ∀ {u u'} (H : T.Tails O u) (H' : T.Tails O u'),
      dist (p H.point) (p' H'.point) = dist (q H.point) (q' H'.point))
    (x x' : T.Complete O) : dist (p x) (p' x') = dist (q x) (q' x') := by
  letI := (T.volume O).metric
  have hd : DenseRange (T.includePoint O) := Completion.denseRange_coe
  refine hd.induction_on₂ (p:=fun a b => dist (p a) (p' b) = dist (q a) (q' b))
    (isClosed_eq ((hp.comp continuous_fst).dist (hp'.comp continuous_snd))
      ((hq.comp continuous_fst).dist (hq'.comp continuous_snd))) (fun u v => ?_) x x'
  rw [← point_bounded,← point_bounded]
  exact he _ _

theorem dist_ext₂ (p : T.Complete O → S.Complete P → W) (q : T.Complete O → S.Complete P → W')
    (hp : ∀ y, Continuous (fun x => p x y)) (hp' : ∀ x, Continuous (p x))
    (hq : ∀ y, Continuous (fun x => q x y)) (hq' : ∀ x, Continuous (q x))
    (he : ∀ {u u' v v'} (H : T.Tails O u) (H' : T.Tails O u')
      (K : S.Tails P v) (K' : S.Tails P v'),
      dist (p H.point K.point) (p H'.point K'.point) = dist (q H.point K.point) (q H'.point K'.point))
    (x x' : T.Complete O) (y y' : S.Complete P) :
    dist (p x y) (p x' y') = dist (q x y) (q x' y') := by
  refine dist_ext (hp y) (hp y') (hq y) (hq y') (fun H H' => ?_) x x'
  exact dist_ext (hp' _) (hp' _) (hq' _) (hq' _) (he H H') y y'

theorem dist_ext₃ (p : T.Complete O → S.Complete P → R.Complete A → W)
    (q : T.Complete O → S.Complete P → R.Complete A → W')
    (hp₁ : ∀ y z, Continuous (fun x => p x y z)) (hp₂ : ∀ x z, Continuous (fun y => p x y z))
    (hp₃ : ∀ x y, Continuous (p x y))
    (hq₁ : ∀ y z, Continuous (fun x => q x y z)) (hq₂ : ∀ x z, Continuous (fun y => q x y z))
    (hq₃ : ∀ x y, Continuous (q x y))
    (he : ∀ {u u' v v' w w'} (H : T.Tails O u) (H' : T.Tails O u')
      (K : S.Tails P v) (K' : S.Tails P v') (J : R.Tails A w) (J' : R.Tails A w'),
      dist (p H.point K.point J.point) (p H'.point K'.point J'.point) =
        dist (q H.point K.point J.point) (q H'.point K'.point J'.point))
    (x x' : T.Complete O) (y y' : S.Complete P) (z z' : R.Complete A) :
    dist (p x y z) (p x' y' z') = dist (q x y z) (q x' y' z') := by
  refine dist_ext (hp₁ y z) (hp₁ y' z') (hq₁ y z) (hq₁ y' z') (fun H H' => ?_) x x'
  refine dist_ext (hp₂ H.point z) (hp₂ H'.point z') (hq₂ H.point z) (hq₂ H'.point z')
    (fun K K' => ?_) y y'
  exact dist_ext (hp₃ _ _) (hp₃ _ _) (hq₃ _ _) (hq₃ _ _) (he H H' K K') z z'

end

namespace CallProduct
variable {U V I J : Type*} [Lattice U] [Lattice V] [Lattice I] [Lattice J]
    {F : Shifted L U} {G : Shifted L V} {B : Shifted L I} {C : Shifted L J}

theorem dist_swap (p : T.CallProduct S F) (q : S.CallProduct T G) (O : X) (P : Y)
    (he : ∀ x x' y y' t, G.call (q.map y x) (q.map y' x') t = F.call (p.map x y) (p.map x' y') t)
    (x x' : T.Complete O) (y y' : S.Complete P) :
    dist (q.complete P O y x) (q.complete P O y' x') = dist (p.complete O P x y) (p.complete O P x' y') := by
  refine dist_ext₂ (fun a b => q.complete P O b a) (p.complete O P)
    (fun b => (q.isometry_right P O b).continuous) (fun a => (q.isometry_left P O a).continuous)
    (fun b => (p.isometry_left O P b).continuous) (fun a => (p.isometry_right O P a).continuous)
    ?_ x x' y y'
  intro u u' v v' H H' K K'
  simp only [complete_point]
  exact Tails.dist_of_call _ _ _ _ (he u u' v v')

variable (p : T.CallProduct B F) (yz : S.CallProduct R B)

abbrev triple (O : X) (P : Y) (A : Z) (x : T.Complete O) (y : S.Complete P) (z : R.Complete A) :=
  p.complete O (yz.map P A) x (yz.complete P A y z)

private theorem cont₁ (y : S.Complete P) (z : R.Complete A) :
    Continuous (fun x => p.triple yz O P A x y z) :=
  (p.isometry_left O (yz.map P A) (yz.complete P A y z)).continuous

private theorem cont₂ (x : T.Complete O) (z : R.Complete A) :
    Continuous (fun y => p.triple yz O P A x y z) :=
  ((p.isometry_right O (yz.map P A) x).comp (yz.isometry_left P A z)).continuous

private theorem cont₃ (x : T.Complete O) (y : S.Complete P) :
    Continuous (p.triple yz O P A x y) :=
  ((p.isometry_right O (yz.map P A) x).comp (yz.isometry_right P A y)).continuous

theorem dist_swap12 (q : S.CallProduct C G) (xz : T.CallProduct R C) (O : X) (P : Y) (A : Z)
    (he : ∀ x x' y y' z z' t, G.call (q.map y (xz.map x z)) (q.map y' (xz.map x' z')) t =
      F.call (p.map x (yz.map y z)) (p.map x' (yz.map y' z')) t)
    (x x' : T.Complete O) (y y' : S.Complete P) (z z' : R.Complete A) :
    dist (q.triple xz P O A y x z) (q.triple xz P O A y' x' z') =
      dist (p.triple yz O P A x y z) (p.triple yz O P A x' y' z') := by
  refine dist_ext₃ (fun a b => q.triple xz P O A b a) (p.triple yz O P A)
    (q.cont₂ xz) (q.cont₁ xz) (fun a b => q.cont₃ xz b a)
    (p.cont₁ yz) (p.cont₂ yz) (p.cont₃ yz) ?_ x x' y y' z z'
  intro u u' v v' w w' H H' K K' M M'
  simp only [triple,complete_point]
  exact Tails.dist_of_call _ _ _ _ (he u u' v v' w w')

theorem dist_rotate (r : R.CallProduct C G) (xy : T.CallProduct S C) (O : X) (P : Y) (A : Z)
    (he : ∀ x x' y y' z z' t, G.call (r.map z (xy.map x y)) (r.map z' (xy.map x' y')) t =
      F.call (p.map x (yz.map y z)) (p.map x' (yz.map y' z')) t)
    (x x' : T.Complete O) (y y' : S.Complete P) (z z' : R.Complete A) :
    dist (r.triple xy A O P z x y) (r.triple xy A O P z' x' y') =
      dist (p.triple yz O P A x y z) (p.triple yz O P A x' y' z') := by
  refine dist_ext₃ (fun a b c => r.triple xy A O P c a b) (p.triple yz O P A)
    (fun b c => r.cont₂ xy c b) (fun a c => r.cont₃ xy c a) (r.cont₁ xy)
    (p.cont₁ yz) (p.cont₂ yz) (p.cont₃ yz) ?_ x x' y y' z z'
  intro u u' v v' w w' H H' K K' M M'
  simp only [triple,complete_point]
  exact Tails.dist_of_call _ _ _ _ (he u u' v v' w w')

end CallProduct
end
end ZilberPink.Spectrum.Presentation.Shifted
