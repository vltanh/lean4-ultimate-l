module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all UltimateL.Basic.Determinacy.AdmissibleNorm
import all UltimateL.Basic.Determinacy.AxiomOfDeterminacy
import all UltimateL.Basic.Determinacy.BranchContradiction
import all UltimateL.Basic.Determinacy.BranchStages
import all UltimateL.Basic.Determinacy.CodedModels
import all UltimateL.Basic.Determinacy.CodingComplexity
import all UltimateL.Basic.Determinacy.CodingLemma
import all UltimateL.Basic.Determinacy.CodingStep
import all UltimateL.Basic.Determinacy.CofinalEmbeddings
import all UltimateL.Basic.Determinacy.ConeMeasure
import all UltimateL.Basic.Determinacy.Cones
import all UltimateL.Basic.Determinacy.Construction
import all UltimateL.Basic.Determinacy.ContinuouslyIllfounded
import all UltimateL.Basic.Determinacy.CopyMaps
import all UltimateL.Basic.Determinacy.DefinableWitness
import all UltimateL.Basic.Determinacy.DependentChoice
import all UltimateL.Basic.Determinacy.Elastic
import all UltimateL.Basic.Determinacy.ElementaryHulls
import all UltimateL.Basic.Determinacy.ExistsPartitionCardinals
import all UltimateL.Basic.Determinacy.ExtenderUltrapower
import all UltimateL.Basic.Determinacy.Extenders
import all UltimateL.Basic.Determinacy.FlipSets
import all UltimateL.Basic.Determinacy.Games
import all UltimateL.Basic.Determinacy.Heights
import all UltimateL.Basic.Determinacy.HomogeneousUB
import all UltimateL.Basic.Determinacy.HullsInV
import all UltimateL.Basic.Determinacy.ImagesOfReals
import all UltimateL.Basic.Determinacy.InductiveSets
import all UltimateL.Basic.Determinacy.Interleaving
import all UltimateL.Basic.Determinacy.Iterations
import all UltimateL.Basic.Determinacy.KunenMeasures
import all UltimateL.Basic.Determinacy.Ladders
import all UltimateL.Basic.Determinacy.LevelUltrapowers
import all UltimateL.Basic.Determinacy.LevelWitness
import all UltimateL.Basic.Determinacy.Lipschitz
import all UltimateL.Basic.Determinacy.MartinSteel
import all UltimateL.Basic.Determinacy.MartinSteelInV
import all UltimateL.Basic.Determinacy.MeasureChoice
import all UltimateL.Basic.Determinacy.MeasureCoding
import all UltimateL.Basic.Determinacy.ModelEmbeddings
import all UltimateL.Basic.Determinacy.Models
import all UltimateL.Basic.Determinacy.NormedTrees
import all UltimateL.Basic.Determinacy.NotExists
import all UltimateL.Basic.Determinacy.PartitionCardinals
import all UltimateL.Basic.Determinacy.PartitionMeasures
import all UltimateL.Basic.Determinacy.RealCodes
import all UltimateL.Basic.Determinacy.RealFormulas
import all UltimateL.Basic.Determinacy.RealizedCopies
import all UltimateL.Basic.Determinacy.RepresentedOrdinals
import all UltimateL.Basic.Determinacy.Rounds
import all UltimateL.Basic.Determinacy.ScaleUniformization
import all UltimateL.Basic.Determinacy.SeedMeasures
import all UltimateL.Basic.Determinacy.SequenceRecursion
import all UltimateL.Basic.Determinacy.Stretching
import all UltimateL.Basic.Determinacy.SystemOperations
import all UltimateL.Basic.Determinacy.Systems
import all UltimateL.Basic.Determinacy.TallLevels
import all UltimateL.Basic.Determinacy.Theta
import all UltimateL.Basic.Determinacy.Types
import all UltimateL.Basic.Determinacy.UltrapowerLos
import all UltimateL.Basic.Determinacy.UltrapowerModel
import all UltimateL.Basic.Determinacy.Wadge
import all UltimateL.Basic.Determinacy.WadgeDeterminacy
import all UltimateL.Basic.Determinacy.WadgeOrder
import all UltimateL.Basic.Determinacy.WeakHomogeneity
import all UltimateL.Basic.Forcing.Absorption
import all UltimateL.Basic.Forcing.BethFixed
import all UltimateL.Basic.Forcing.BoxExtension
import all UltimateL.Basic.Forcing.Closed
import all UltimateL.Basic.Forcing.Descent
import all UltimateL.Basic.Forcing.Distributive
import all UltimateL.Basic.Forcing.Evaluate
import all UltimateL.Basic.Forcing.Extension
import all UltimateL.Basic.Forcing.ExtensionAxioms
import all UltimateL.Basic.Forcing.ExtensionZFC
import all UltimateL.Basic.Forcing.Filter
import all UltimateL.Basic.Forcing.GenericExtension
import all UltimateL.Basic.Forcing.Iteration
import all UltimateL.Basic.Forcing.LevyCollapse
import all UltimateL.Basic.Forcing.NameRank
import all UltimateL.Basic.Forcing.Names
import all UltimateL.Basic.Forcing.Ordinals
import all UltimateL.Basic.Forcing.Prikry
import all UltimateL.Basic.Forcing.Quotient
import all UltimateL.Basic.Forcing.Relation
import all UltimateL.Basic.Forcing.SetExtension
import all UltimateL.Basic.Forcing.SmallExtensions
import all UltimateL.Basic.Forcing.SmallForcing
import all UltimateL.Basic.Forcing.SymmetricChain
import all UltimateL.Basic.Forcing.SymmetricCollapse
import all UltimateL.Basic.Forcing.Transfer
import all UltimateL.Basic.Forcing.UniformRelation
import all UltimateL.Basic.HODWoodin.BoundedWoodin
import all UltimateL.Basic.HODWoodin.ConeDeterminacy
import all UltimateL.Basic.HODWoodin.ConeDichotomy
import all UltimateL.Basic.HODWoodin.ConeExtender
import all UltimateL.Basic.HODWoodin.ConeInaccessible
import all UltimateL.Basic.HODWoodin.ConeWoodin
import all UltimateL.Basic.HODWoodin.DegreeModels
import all UltimateL.Basic.HODWoodin.DegreePrikry
import all UltimateL.Basic.HODWoodin.GenericPreservation
import all UltimateL.Basic.HODWoodin.LargeSets
import all UltimateL.Basic.HODWoodin.LevelFacts
import all UltimateL.Basic.HODWoodin.ReflectionCodes
import all UltimateL.Basic.HODWoodin.ReflectionFunction
import all UltimateL.Basic.HODWoodin.StrongNormality
import all UltimateL.Basic.HODWoodin.StrongNormalityCore
import all UltimateL.Basic.HODWoodin.SymmetricReals
import all UltimateL.Basic.HODWoodin.Vopenka
import all UltimateL.Basic.HODWoodin.WoodinModel
import all UltimateL.Basic.OrdinalDefinability.BasisDefs
import all UltimateL.Basic.OrdinalDefinability.BasisUB
import all UltimateL.Basic.OrdinalDefinability.Defs
import all UltimateL.Basic.OrdinalDefinability.HOD
import all UltimateL.Basic.OrdinalDefinability.HODL
import all UltimateL.Basic.OrdinalDefinability.Hulls
import all UltimateL.Basic.OrdinalDefinability.InL
import all UltimateL.Basic.OrdinalDefinability.MeasuresAboveTheta
import all UltimateL.Basic.OrdinalDefinability.NoMeasure
import all UltimateL.Basic.Reflection.CompareTrees
import all UltimateL.Basic.Reflection.ConeBranches
import all UltimateL.Basic.Reflection.ConeUltrapower
import all UltimateL.Basic.Reflection.GenericBranches
import all UltimateL.Basic.Reflection.HullLevel
import all UltimateL.Basic.Reflection.HullStatement
import all UltimateL.Basic.Reflection.LevelReduction
import all UltimateL.Basic.Reflection.Main
import all UltimateL.Basic.Reflection.PointedCodes
import all UltimateL.Basic.Reflection.PointedReal
import all UltimateL.Basic.Reflection.PrikryTrees
import all UltimateL.Basic.Reflection.SectionTrees
import all UltimateL.Basic.Reflection.Setting
import all UltimateL.Basic.Reflection.StationaryMissedSets
import all UltimateL.Basic.Reflection.SymmetricExtension
import all UltimateL.Basic.Reflection.SymmetricLevel
import all UltimateL.Basic.Reflection.UltrapowerTreeAbsoluteness
import all UltimateL.Basic.Reflection.WoodinModelTrees
import all UltimateL.Basic.SetTheory.Axioms
import all UltimateL.Basic.SetTheory.BethFixed
import all UltimateL.Basic.SetTheory.BrouwerKleene
import all UltimateL.Basic.SetTheory.Cardinals
import all UltimateL.Basic.SetTheory.Choice
import all UltimateL.Basic.SetTheory.ClassReflection
import all UltimateL.Basic.SetTheory.ClassStructure
import all UltimateL.Basic.SetTheory.Closure
import all UltimateL.Basic.SetTheory.Club
import all UltimateL.Basic.SetTheory.Collapse
import all UltimateL.Basic.SetTheory.Constructible
import all UltimateL.Basic.SetTheory.ConstructibleChoice
import all UltimateL.Basic.SetTheory.ConstructibleCodes
import all UltimateL.Basic.SetTheory.ConstructibleModel
import all UltimateL.Basic.SetTheory.Definability
import all UltimateL.Basic.SetTheory.DefnAttr
import all UltimateL.Basic.SetTheory.Delta0
import all UltimateL.Basic.SetTheory.Delta0Embeddings
import all UltimateL.Basic.SetTheory.DerivedMeasures
import all UltimateL.Basic.SetTheory.Elementary
import all UltimateL.Basic.SetTheory.EndEmbedding
import all UltimateL.Basic.SetTheory.FinSeqOrder
import all UltimateL.Basic.SetTheory.Hessenberg
import all UltimateL.Basic.SetTheory.InnerMeasures
import all UltimateL.Basic.SetTheory.LargeCardinals
import all UltimateL.Basic.SetTheory.LeastLevel
import all UltimateL.Basic.SetTheory.Levy
import all UltimateL.Basic.SetTheory.LevyAbsoluteness
import all UltimateL.Basic.SetTheory.LevyLevels
import all UltimateL.Basic.SetTheory.Lift
import all UltimateL.Basic.SetTheory.Magidor
import all UltimateL.Basic.SetTheory.Measures
import all UltimateL.Basic.SetTheory.ModelsOfZFC
import all UltimateL.Basic.SetTheory.ModerateMeasures
import all UltimateL.Basic.SetTheory.Mostowski
import all UltimateL.Basic.SetTheory.Naturals
import all UltimateL.Basic.SetTheory.OrderType
import all UltimateL.Basic.SetTheory.Ordinals
import all UltimateL.Basic.SetTheory.RankAlgebra
import all UltimateL.Basic.SetTheory.Recursion
import all UltimateL.Basic.SetTheory.ReflectingExtension
import all UltimateL.Basic.SetTheory.Reflection
import all UltimateL.Basic.SetTheory.Satisfaction
import all UltimateL.Basic.SetTheory.SetModels
import all UltimateL.Basic.SetTheory.Sets
import all UltimateL.Basic.SetTheory.Skolem
import all UltimateL.Basic.SetTheory.SmallSets
import all UltimateL.Basic.SetTheory.Stationary
import all UltimateL.Basic.SetTheory.Submodel
import all UltimateL.Basic.SetTheory.Supercompact
import all UltimateL.Basic.SetTheory.Uniform
import all UltimateL.Basic.SetTheory.UniformAttr
import all UltimateL.Basic.SetTheory.UniformRecursion
import all UltimateL.Basic.SetTheory.UniformTerms
import all UltimateL.Basic.SetTheory.WoodinEmbeddings
import all UltimateL.Basic.SetTheory.WoodinLimit
import all UltimateL.Basic.StationaryTower.CaptureChain
import all UltimateL.Basic.StationaryTower.Defs
import all UltimateL.Basic.StationaryTower.EndExtension
import all UltimateL.Basic.StationaryTower.ExistsCollapse
import all UltimateL.Basic.StationaryTower.GenericUltrapower
import all UltimateL.Basic.StationaryTower.HullOrdinals
import all UltimateL.Basic.StationaryTower.HullPair
import all UltimateL.Basic.StationaryTower.ImageOfTrees
import all UltimateL.Basic.StationaryTower.InternalCollapse
import all UltimateL.Basic.StationaryTower.MeasureTransfer
import all UltimateL.Basic.StationaryTower.Normality
import all UltimateL.Basic.StationaryTower.OmegaClosed
import all UltimateL.Basic.StationaryTower.Ordinals
import all UltimateL.Basic.StationaryTower.SmallTowers
import all UltimateL.Basic.StationaryTower.SymmetricExtension
import all UltimateL.Basic.StationaryTower.Transfer
import all UltimateL.Basic.StationaryTower.WellFounded
import all UltimateL.Basic.StationaryTower.WoodinCapturing
import all UltimateL.Basic.Suslin.BoundingLemma
import all UltimateL.Basic.Suslin.Captured
import all UltimateL.Basic.Suslin.ClassRelations
import all UltimateL.Basic.Suslin.CodeClasses
import all UltimateL.Basic.Suslin.CodeParts
import all UltimateL.Basic.Suslin.CodedRelations
import all UltimateL.Basic.Suslin.CodesOfTypes
import all UltimateL.Basic.Suslin.ConeGame
import all UltimateL.Basic.Suslin.CriticalCodes
import all UltimateL.Basic.Suslin.EvaluatedCodes
import all UltimateL.Basic.Suslin.GoodClasses
import all UltimateL.Basic.Suslin.GoodTree
import all UltimateL.Basic.Suslin.GoodTreeDefs
import all UltimateL.Basic.Suslin.InfinitaryCodes
import all UltimateL.Basic.Suslin.LargerModel
import all UltimateL.Basic.Suslin.LargestSuslin
import all UltimateL.Basic.Suslin.LocalConditions
import all UltimateL.Basic.Suslin.NoDivergence
import all UltimateL.Basic.Suslin.NotCoSuslin
import all UltimateL.Basic.Suslin.OrdinalDeterminacy
import all UltimateL.Basic.Suslin.PointedFunctions
import all UltimateL.Basic.Suslin.PointedTrees
import all UltimateL.Basic.Suslin.SecondPeriodicity
import all UltimateL.Basic.Suslin.SmallTrees
import all UltimateL.Basic.Suslin.StrongCodes
import all UltimateL.Basic.Suslin.SuslinCoreDefs
import all UltimateL.Basic.Suslin.SuslinDescent
import all UltimateL.Basic.Suslin.SuslinOfCodes
import all UltimateL.Basic.Suslin.SuslinStructure
import all UltimateL.Basic.Suslin.SuslinTopDefs
import all UltimateL.Basic.Suslin.SuslinTrees
import all UltimateL.Basic.Suslin.SuslinTypes
import all UltimateL.Basic.Suslin.TraceList
import all UltimateL.Basic.Suslin.TraceRelations
import all UltimateL.Basic.Suslin.TreeScale
import all UltimateL.Basic.Suslin.TreeSections
import all UltimateL.Basic.Suslin.TreeTypes
import all UltimateL.Basic.Suslin.TypeClassBound
import all UltimateL.Basic.Suslin.TypeCodeLength
import all UltimateL.Basic.Suslin.TypeSemiscale
import all UltimateL.Basic.Suslin.WellorderedUnions
import all UltimateL.Basic.Ultrapower.Los
import all UltimateL.Basic.UniversallyBaire.Absoluteness
import all UltimateL.Basic.UniversallyBaire.Agreement
import all UltimateL.Basic.UniversallyBaire.BelowLimit
import all UltimateL.Basic.UniversallyBaire.BranchMeasures
import all UltimateL.Basic.UniversallyBaire.ClosedForcing
import all UltimateL.Basic.UniversallyBaire.Closure
import all UltimateL.Basic.UniversallyBaire.CollapseReduction
import all UltimateL.Basic.UniversallyBaire.CountableSystem
import all UltimateL.Basic.UniversallyBaire.Defs
import all UltimateL.Basic.UniversallyBaire.ExistsTrees
import all UltimateL.Basic.UniversallyBaire.Flip
import all UltimateL.Basic.UniversallyBaire.FlipOfChoice
import all UltimateL.Basic.UniversallyBaire.GenericPoints
import all UltimateL.Basic.UniversallyBaire.HomogeneousRanks
import all UltimateL.Basic.UniversallyBaire.HomogeneousTrees
import all UltimateL.Basic.UniversallyBaire.InitialTrees
import all UltimateL.Basic.UniversallyBaire.MartinSolovay
import all UltimateL.Basic.UniversallyBaire.MeasureSystem
import all UltimateL.Basic.UniversallyBaire.MissedNames
import all UltimateL.Basic.UniversallyBaire.MissedSets
import all UltimateL.Basic.UniversallyBaire.OfTrees
import all UltimateL.Basic.UniversallyBaire.Pi2
import all UltimateL.Basic.UniversallyBaire.Preservation
import all UltimateL.Basic.UniversallyBaire.RealQuantifiers
import all UltimateL.Basic.UniversallyBaire.Semiscales
import all UltimateL.Basic.UniversallyBaire.SmallExtensionMeasures
import all UltimateL.Basic.UniversallyBaire.SuslinSets
import all UltimateL.Basic.UniversallyBaire.SystemTrees
import all UltimateL.Basic.UniversallyBaire.Threads
import all UltimateL.Basic.UniversallyBaire.TreeAbsoluteness
import all UltimateL.Basic.UniversallyBaire.Trees
import all UltimateL.External.Larson.Agreement
import all UltimateL.External.Steel.GenericEmbedding
import all UltimateL.External.Woodin.Defs
import all UltimateL.External.Woodin.NotSealedProof
import all UltimateL.External.Woodin.ReflectedSentence
import all UltimateL.External.Woodin.ReflectionTheoremProof
import all UltimateL.External.Woodin.Sealing
import all UltimateL.External.Woodin.UncodedReal
import all UltimateL.External.Woodin.WeakSealing
import all UltimateL.MainResults
import all UltimateL.Section2.Capturing
import all UltimateL.Section2.Cofinality
import all UltimateL.Section2.Collapse
import all UltimateL.Section2.Covering
import all UltimateL.Section2.DirectArgument
import all UltimateL.Section2.Equality
import all UltimateL.Section2.ExistsFrame
import all UltimateL.Section2.Frame
import all UltimateL.Section2.KeyUltrapower
import all UltimateL.Section2.MainTheorem
import all UltimateL.Section2.Poset
import all UltimateL.Section2.SelfGeneric
import all UltimateL.Section2.Theorem2_1
import all UltimateL.Section2.Transfer
import all UltimateL.Section3.Closure
import all UltimateL.Section3.Conjecture
import all UltimateL.Section3.Inclusion
import all UltimateL.Section3.Sealing
import all UltimateL.Section3.Sealing2
import all UltimateL.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the library: a module that is missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Feng, Magidor and Woodin, characterization by trees", ``SetModel.isUB_iff_isCompl),
   ("Steel, Corollary 4.6", ``UltimateL.Steel.corollary4_6),
   ("Larson, agreement of V[J] and V[H]", ``UltimateL.Larson.agreement),
   ("Woodin, Weak Sealing Theorem", ``UltimateL.weakSealing),
   ("Woodin, Remark 4.4", ``UltimateL.Woodin.notSealed)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("Theorem 2.1", ``UltimateL.theorem2_1),
   ("Lemma 2.6 (projection)", ``UltimateL.Frame.projection),
   ("Lemma 2.7 (closure)", ``UltimateL.dirClosed_xR),
   ("Lemma 2.8 (capturing)", ``UltimateL.Frame.capturing),
   ("Corollary 2.9 (self-generic model)", ``UltimateL.Frame.selfGeneric),
   ("Lemma 2.12 (covering)", ``UltimateL.Frame.covering),
   ("Corollary 2.13 (unbounded)", ``UltimateL.Frame.unbounded),
   ("Lemma 2.14 (order type)", ``UltimateL.Frame.exists_otp),
   ("Lemma 2.14 (collapse of δ)", ``UltimateL.Frame.e_δ),
   ("Lemma 2.14 (collapse of 𝒳_*)", ``UltimateL.Frame.col_mₗ),
   ("Lemma 2.14", ``UltimateL.Frame.computation_collapse),
   ("Lemma 2.15 (generic filter)", ``UltimateL.Frame.G),
   ("Lemma 2.17 (E_x is dense)", ``UltimateL.Frame.dense_E),
   ("Lemma 2.17 (well-foundedness)", ``UltimateL.Frame.exists_isColl),
   ("Lemma 2.17 (values)", ``UltimateL.Frame.isColl_value),
   ("Lemma 2.17", ``UltimateL.Frame.key_ultrapower),
   ("Equality (Υ), first inclusion", ``UltimateL.Frame.exists_ε_eq_ηΘ),
   ("Equality (Υ), second inclusion", ``UltimateL.Frame.exists_ηΘ_eq_ε),
   ("Equality (Υ)", ``UltimateL.Frame.equality),
   ("Theorem 3.2", ``SetModel.isUB_iff_isCompl),
   ("Lemma 3.3", ``SetModel.IsUB.chkEmb),
   ("Theorem 3.4, inclusion", ``UltimateL.image_uBs_subset),
   ("Theorem 3.4, full tower", ``UltimateL.towerSealing_full),
   ("Theorem 3.4", ``UltimateL.theorem3_4),
   ("Theorem 3.7", ``UltimateL.theorem3_7),
   ("Corollary 3.8", ``UltimateL.corollary3_8),
   ("Corollary 3.9, main step", ``UltimateL.not_isUltimateL_of_weakExtender),
   ("Corollary 3.9", ``UltimateL.corollary3_9),
   ("Steel, Corollary 4.6", ``UltimateL.Steel.corollary4_6),
   ("Larson, agreement of V[J] and V[H]", ``UltimateL.Larson.agreement),
   ("Woodin, Weak Sealing Theorem", ``UltimateL.weakSealing),
   ("Woodin, Remark 4.4", ``UltimateL.Woodin.notSealed)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/UltimateL/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``UltimateLChallenge.exists_genExt, ``UltimateLChallenge.genExt_unique, ``UltimateLChallenge.theorem2_1,
    ``UltimateLChallenge.towerSealing_full, ``UltimateLChallenge.theorem3_4, ``UltimateLChallenge.theorem3_7,
    ``UltimateLChallenge.corollary3_8, ``UltimateLChallenge.not_isUltimateL_of_weakExtender,
    ``UltimateLChallenge.corollary3_9]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `UltimateL` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`UltimateL).isPrefixOf m && m != `UltimateL.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no comma, and no space unless they begin like a label of a lemma or a
corollary: the candidates for its TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    let spaces : Bool := part.toList.any (·.isWhitespace) && !("lemma:".isPrefixOf part || "cor:".isPrefixOf part)
    if inside && !part.isEmpty && !part.toList.contains ',' && !spaces then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
