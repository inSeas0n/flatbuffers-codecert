import FlatBuffersCodeCert.Spec.VectorSchema

open FlatBuffersCodeCert.Spec.VectorSchema

private def jsonBool (b : Bool) : String :=
  match b with
  | true => "true"
  | false => "false"

private def jsonNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def formatVector (v : GoldenVector) : String :=
  "    {\n" ++
  s!"      \"id\": \"{v.vecId}\",\n" ++
  s!"      \"invariant\": \"{v.invariant}\",\n" ++
  s!"      \"p1\": {v.p1},\n" ++
  s!"      \"p2\": {v.p2},\n" ++
  s!"      \"p3\": {v.p3},\n" ++
  s!"      \"p4\": {v.p4},\n" ++
  s!"      \"p5\": {v.p5},\n" ++
  s!"      \"p6\": {v.p6},\n" ++
  s!"      \"p7\": {v.p7},\n" ++
  s!"      \"p8\": {v.p8},\n" ++
  s!"      \"p9\": {v.p9},\n" ++
  s!"      \"soff\": {v.soff},\n" ++
  s!"      \"flag1\": {jsonBool v.flag1},\n" ++
  s!"      \"flag2\": {jsonBool v.flag2},\n" ++
  s!"      \"bytes\": {jsonNatList v.bytes},\n" ++
  s!"      \"expected_accept\": {jsonBool v.expectedAccept}\n" ++
  "    }"

private def buildJson : String :=
  let rows := String.intercalate ",\n" (allGoldenVectors.map formatVector)
  "{\n" ++
  "  \"schema_version\": \"flatbuffers-golden-vectors-v1\",\n" ++
  "  \"upstream_repo\": \"https://github.com/google/flatbuffers\",\n" ++
  "  \"upstream_tag\": \"v26.12.11\",\n" ++
  "  \"upstream_commit\": \"2dd7856f43061de02fae4f41470149fe108dd1b8\",\n" ++
  s!"  \"total_vectors\": {allGoldenVectors.length},\n" ++
  s!"  \"accept_vectors\": {countAccept allGoldenVectors},\n" ++
  s!"  \"reject_vectors\": {countReject allGoldenVectors},\n" ++
  "  \"vectors\": [\n" ++
  rows ++ "\n" ++
  "  ]\n" ++
  "}\n"

def main (args : List String) : IO Unit := do
  let payload := buildJson
  match args with
  | ["--stdout"] => IO.print payload
  | _ => IO.FS.writeFile "../artifacts/golden_vectors.json" payload
