import ZilberPink.HiggsGermVertical

/-! Horizontal parameter derivatives need only be controlled modulo
the first negative step at a moving puncture. -/

namespace ZilberPink.Coordinates.HiggsGerm

open Set Matrix Filter PuncturedLine FixedPart HodgeMinors AffineLine PlaneVariation Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {p : ℤ} {V : Variation (model P) r} {f : Space P → Vec r}

theorem Infinitesimal.horizontal (h : Infinitesimal V f)
    (hs : ∀ p < -1, Subpower P (size V p (component V f p)))
    (he : ∀ p < -1, ∀ g, Field V p g → Subpower P (size V p g) → g = 0) : Above V f (-1) := by
  have hk (n : ℕ) : Above V f (-(n:ℤ)-1) → Above V f (-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro ha
      have hp : -(↑(n+1):ℤ)-1 < -1 := by omega
      have hh := ha.succ (he _ hp _ (h.field (by omega) ha) (hs _ hp))
      apply ih
      rwa [show -(↑(n+1):ℤ)-1+1 = -(n:ℤ)-1 by omega] at hh
  apply hk (Finset.univ.sup (fun i => (V.label i).natAbs))
  intro x
  apply (FiniteMonodromy.mem_columns (V.polarized _ _ (V.covers x)).basis _ _).mpr
  intro i hi
  change ¬ -(↑(Finset.univ.sup (fun j => (V.label j).natAbs)):ℤ) - 1 ≤ V.label i at hi
  have ht := Finset.le_sup (f := fun j => (V.label j).natAbs) (Finset.mem_univ i)
  change (V.label i).natAbs ≤ _ at ht
  have : -((V.label i).natAbs:ℤ) ≤ V.label i := by rw [Int.natCast_natAbs]; exact neg_abs_le _
  omega

private theorem size_transverse (hp : p < -1) {t : ℂ} {x : Space P} (γ : Path ((model P).point (line P t)) ((model P).point x))
    {u : Vec r} (he : (V.transportChange γ).l.mulVec (f (line P t)) - u ∈
      step V.label (V.transportedFrame γ).val (-1)) :
    size V p (component V f p) t = mass V.weight V.label (V.Q x) (V.transportedFrame γ).val u p := by
  let e := V.transportChange γ
  let B := V.H (line P t) (line P t)
  let z := e.l.mulVec (f (line P t))
  have hh := component_sub (x := z) (V.polarized_transportedFrame γ).basis (step_incl (show p+1 ≤ -1 by omega) he)
  change hodgeComponent V.label (e.l*B) (z-(z-u)) p = hodgeComponent V.label (e.l*B) z p at hh
  rw [sub_sub_cancel] at hh
  change _ = FiniteMonodromy.energy _ _ _ (hodgeComponent V.label (e.l*B) u p)
  rw [hh,component_transport,show z = e.l.mulVec _ from rfl,mulVec_mulVec,e.vl,one_mulVec]
  exact (energy_transport _ _ _ (V.transportChange_isometry γ)).symm

def TransverseEstimate (V : Variation (model P) r) (f : Space P → Vec r) (q : Pole P) : Prop :=
  ∃ (m : ℕ) (b : ℝ) (x : Space P) (H : ℂ → Mat r) (u : ℂ → Vec r),
    0 < m ∧ 0 < b ∧ (∀ z ∈ upper, HorizontalAt V.weight V.label (V.Q x) H z) ∧ Slow (fun t => ‖u t‖) ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), let y := line P (q.back (q.scale*t^m))
      ∃ γ : Path ((model P).point y) ((model P).point x), (V.transportedFrame γ).val = diskFrame H b m t ∧
        (V.transportChange γ).l.mulVec (f y) - u t ∈ step V.label (V.transportedFrame γ).val (-1)

theorem subpower_of_transverse (h : ∀ q, TransverseEstimate V f q) (hp : p < -1) :
    Subpower P (size V p (component V f p)) := by
  apply Subpower.of_ramified
  intro q
  obtain ⟨m,b,x,H,u,hm,hb,hh,hu,hf⟩ := h q
  obtain ⟨C,N,hC,he⟩ := slow_mass hb hh hu p m
  refine ⟨m,hm,C,N,hC,?_⟩
  filter_upwards [hf,he] with t ht hs
  obtain ⟨γ,hγ,hg⟩ := ht
  rw [size_transverse hp γ hg,hγ]
  exact hs

open EndHodge
variable {q : Pole P}

def TransverseAt (T : Space P → Mat r) (E : V.EndBasis (line P) q) : Prop :=
  ∃ G : ℂ → Mat r, AnalyticAt ℂ G 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), let x := line P (E.place t)
    T x - E.ramified t * G t * (E.ramified t)⁻¹ ∈ endFiltration V.label (V.H x x) (-1)

private theorem pack_sandwich (A B : Mat r) : pack (A * B * A⁻¹) = (action A).mulVec (pack B) := by
  apply (unpackEquiv r).injective
  change unpack (pack (A * B * A⁻¹)) = unpack ((action A).mulVec (pack B))
  rw [action,unpack_mulVec,unpack_pack,unpack_pack]

theorem TransverseAt.estimate {T : Space P → Mat r} {E : V.EndBasis (line P) q} (h : TransverseAt T E) :
    TransverseEstimate V.endomorphisms (pack ∘ T) q := by
  obtain ⟨G,hG,h⟩ := h
  let u := fun t => pack (phase E.G.D.N (-logCoord t) * G t * phase E.G.D.N (logCoord t))
  refine ⟨E.G.D.m,E.G.k,E.x,action ∘ E.half,u,E.G.D.pos,E.G.bounds.ramified.pos,
    horizontal_end E.G.bounds.ramified.horizontal,slow_twist E.G.D.nilp hG,?_⟩
  filter_upwards [eventually_disk,h] with t ht h
  let y := line P (E.place t)
  obtain ⟨γ,hγ,hb⟩ := E.marker_path ht.1 ht.2.le
  have hd : (V.endomorphisms.transportedFrame γ).val = action (V.transportedFrame γ).val := by
    change (V.endomorphisms.transportChange γ).l * action (V.H y y) = action ((V.transportChange γ).l * V.H y y)
    rw [V.end_transport,action_mul]
  refine ⟨γ,hd.trans (congrArg action hb),?_⟩
  let Z := E.ramified t * G t * (E.ramified t)⁻¹
  have hu : (V.endomorphisms.transportChange γ).l.mulVec (pack Z) = u t := by
    rw [V.end_transport,hγ,show pack Z = _ from pack_sandwich _ _,mulVec_mulVec,← action_mul,E.marker_ramified ht.1 ht.2.le,
      ← pack_sandwich,inv_eq_right_inv (phase_neg_mul _ _)]
  have hv : pack (T y - Z) ∈ step (label V.label) (action (V.H y y)) (-1) := by
    rw [step_iff (V.polarized _ _ (V.covers y)).basis,unpack_pack]
    exact h
  change (V.endomorphisms.transportChange γ).l.mulVec (pack (T y)) - u t ∈
    step (label V.label) ((V.endomorphisms.transportChange γ).l * action (V.H y y)) (-1)
  rw [← hu,← mulVec_sub,step,columnSpace_mul]
  exact ⟨_,hv,rfl⟩

theorem EndVanishing.horizontal (hv : EndVanishing V) {T : Space P → Mat r}
    (hf : Infinitesimal V.endomorphisms (pack ∘ T))
    (he : ∀ q, TransverseAt T (V.endBasis (line_curve P) q)) (x : Space P) :
    T x ∈ endFiltration V.label (V.H x x) (-1) := by
  have hh := hf.horizontal (fun _ hp => subpower_of_transverse (fun q => (he q).estimate) hp)
    (fun _ hp => hv _ (by omega)) x
  simpa only [Function.comp_apply,unpack_pack] using
    (step_iff (V.polarized _ _ (V.covers x)).basis (-1) _).mp hh

end
end ZilberPink.Coordinates.HiggsGerm
