import ZilberPink.DirichletIterationKernel
import ZilberPink.DirichletIterationVariable
import ZilberPink.DirichletIterationTranslation

/-!
# All derivatives of the mesh integrands on compact sheets
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set MeasureTheory Hermitian Cut
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {α F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {K U V : Set ℂ} (B : Deformation U)

def Controlled (V : Set ℂ) : Prop := ∀ Y : Set ℂ, IsCompact Y →
    let f := fun i : ↥(V ×ˢ Y) => fun p => B.ratio (p+i.val)
    BoundedJets f 0 ∧ BoundedJets (fun i => (1-f i * star (f i))⁻¹) 0

theorem controlled_of_compact (hc : IsCompact V) (hV : V ⊆ U) : Controlled B V := by
  intro Y hY
  have h := fun (p : Point) (hp : p ∈ V ×ˢ Y) => (B.geometry (hV hp.1) p.2).2
  exact ⟨BoundedJets.compact (hc.prod hY) (fun p hp => (h p hp).1),
    BoundedJets.compact (hc.prod hY) (fun p hp => (h p hp).2)⟩

theorem controlled_zero (h : B.ratio = 0) : Controlled B univ := by
  intro Y _
  simp only [h,Pi.zero_apply]
  exact ⟨BoundedJets.const 0,BoundedJets.const ((1-0*star (0:ℂ))⁻¹)⟩

private theorem advance_bounded {v : α → Point} {t : α → ℂ} {Y : Set ℂ} {μ : Point → ℂ}
    (h : let f := fun i : ↥(V ×ˢ Y) => fun p => μ (p+i.val)
      BoundedJets f 0 ∧ BoundedJets (fun i => (1-f i * star (f i))⁻¹) 0)
    (hv : ∀ i, (v i).2 ∈ Y) (d : ℂ) (hd : ∀ i, t i+(v i).1.re • d ∈ V) :
    let g := fun i y => μ (advance (t i) d (y+v i))
    BoundedJets g 0 ∧ BoundedJets (fun i => (1-g i * star (g i))⁻¹) 0 := by
  let iy := fun i => (⟨advance (t i) d (v i),hd i,hv i⟩ : ↥(V ×ˢ Y))
  exact ⟨BoundedJets.advanced (A := fun _ => μ) (d := d) (t := t) (v := v) (h.1.select iy),
    BoundedJets.advanced (A := fun _ => (1-μ * star μ)⁻¹) (d := d) (t := t) (v := v) (h.2.select iy)⟩

namespace Packet

variable (P : Packet X ρ K) (S : Sheet X) {Y : Set ℂ} {c : ℂ}

theorem local_bounds (hp : P.Repeats) (hB : Controlled B V) (hY : IsCompact Y)
    (hK : Y ⊆ K) (hS : Y ⊆ S.region) (δ : α → {s // Small c s}) (n : α → ℕ)
    (t : α → ℂ) (v : α → Point) (hb : ∀ i, InBand V c (t i) (v i).1.re) (hv : ∀ i, (v i).2 ∈ Y) :
    BoundedJets (fun i y => (P.iterate (δ i).property (n i)).localKernel B c (t i) S (y+v i)) 0 := by
  let Q := fun i => P.iterate (δ i).property (n i)
  let H := fun j i y => (Q i).moving (t i) S j (y+v i)
  let M := fun i y => (Q i).mixedField c (t i) S (y+v i)
  let μ := fun d i y => B.ratio (advance (t i) d (y+v i))
  let s := fun i y => (y+v i).1.re
  have hs : BoundedJets s 0 := BoundedJets.lengths fun i => (hb i).1
  have hsmall (i : α) : Small c (s i 0) := by simpa only [s,zero_add] using (hb i).2.1
  obtain ⟨hA,b,hpos,hsec⟩ := P.uniform_centers S hp hY hK hS c
  let ix (j : Fin 4) (i : α) : {s // Small c s} × ℕ × ℂ × Y :=
    (δ i,n i,(advance (t i) (direction j) (v i)).1,⟨(v i).2,hv i⟩)
  have hH (j : Fin 4) : BoundedJets (H j) 0 :=
    BoundedJets.advanced (A := fun i => (Q i).field S) (d := direction j) (t := t) (v := v) (hA.select (ix j))
  have he (i : α) (j : Fin 4) : Sector b (H j i 0) := by
    have ha : Sector b ((Q i).field S (0+advance (t i) (direction j) (v i))) := hsec (ix j i)
    simpa only [H,moving,Function.comp_apply,zero_add] using ha
  have hM : BoundedJets M 0 := hs.mean hH hpos hsmall he
  have hms (i : α) : Sector b (M i 0) := Sector.mean (hsmall i) hpos (he i)
  have hl (d : ℂ) (hd : ∀ i, t i+(v i).1.re • d ∈ V) :
      BoundedJets (μ d) 0 ∧ BoundedJets (fun i => (1-μ d i * star (μ d i))⁻¹) 0 :=
    advance_bounded (hB Y hY) hv d hd
  have hu (j : Fin 4) : BoundedJets
      (fun i y => mass c (s i y) j * (Dirichlet.density (H j i) (μ (direction j) i) Z y).re) 0 := by
    obtain ⟨h₁,h₂⟩ := hl (direction j) fun i => (hb i).2.2.2 j
    exact (hs.mass j c).mul (((hH j).density ((hH j).inverse hpos (fun i => he i j)) h₁ h₂ Z).map Complex.reCLM.contDiff)
  obtain ⟨h₁,h₂⟩ := hl 0 (fun i => by simpa only [smul_zero,add_zero] using (hb i).2.2.1)
  have hJ := (BoundedJets.sum Finset.univ hu).sub
    ((hM.density (hM.inverse hpos hms) h₁ h₂ Z).map Complex.reCLM.contDiff)
  refine hJ.congr fun i => .of_forall fun y => ?_
  have hd (d : ℂ) (A : Point → Mat r) :
      Dirichlet.density (fun p => A (p+v i)) (μ d i) Z y =
        Dirichlet.density A (B.ratio ∘ advance (t i) d) Z (y+v i) :=
    density_translate A (B.ratio ∘ advance (t i) d) (v i) y
  simp only [Pi.sub_apply,Function.comp_apply,H,M,hd]
  rfl

end Packet
end
end ZilberPink.Energy.Dirichlet.Weighted
