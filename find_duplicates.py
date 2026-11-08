import os
import sys
import hashlib
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed

def calculate_file_hash(file_path, chunk_size=65536):
    """Calculate MD5 hash of a file using larger chunks for better performance."""
    hash_md5 = hashlib.md5()
    try:
        with open(file_path, "rb") as f:
            for chunk in iter(lambda: f.read(chunk_size), b""):
                hash_md5.update(chunk)
        return file_path, hash_md5.hexdigest()
    except Exception as e:
        print(f"Error reading {file_path}: {e}")
        return file_path, None

def find_duplicate_files(start_dir):
    """Find duplicate .py files efficiently using size grouping and multiprocessing."""
    if not os.path.isdir(start_dir):
        print(f"Error: '{start_dir}' is not a valid directory.")
        return {}

    print(f"Scanning directory tree for .py files in: {start_dir} ...")
    size_groups = defaultdict(list)
    
    # Phase 1: Group only .py files by size
    for root, _, files in os.walk(start_dir):
        for file in files:
            if file.lower().endswith('.py') and not file.lower() in ['__init__.py','conftest.py']:  # Exclude common non-duplicate files
                file_path = os.path.join(root, file)
                try:
                    file_size = os.path.getsize(file_path)
                    if file_size > 0:  # Skip empty files
                        size_groups[file_size].append(file_path)
                except Exception as e:
                    print(f"Error accessing {file_path}: {e}")
                
    # Filter out sizes that only appear once
    potential_duplicates = [paths for paths in size_groups.values() if len(paths) > 1]
    
    total_files_to_hash = sum(len(group) for group in potential_duplicates)
    if total_files_to_hash == 0:
        print("No matching .py files with identical sizes found to hash.")
        return {}

    print(f"Found {total_files_to_hash} Python files in size collision groups. Hashing...")

    # Phase 2: Hash only files that share the same size using parallel processing
    file_hashes = defaultdict(list)
    
    with ProcessPoolExecutor() as executor:
        futures = []
        for group in potential_duplicates:
            for file_path in group:
                futures.append(executor.submit(calculate_file_hash, file_path))
                
        for future in as_completed(futures):
            file_path, file_hash = future.result()
            if file_hash:
                file_hashes[file_hash].append(file_path)
                
    # Filter hashes with multiple files
    duplicates = {k: v for k, v in file_hashes.items() if len(v) > 1}
    return duplicates

if __name__ == "__main__":
    # Target folder can be passed via command line, defaults to current working directory
    if len(sys.argv) > 1:
        target_dir = sys.argv[1]
    else:
        target_dir = os.getcwd() 
        
    duplicates = find_duplicate_files(target_dir)
    
    if duplicates:
        print("\nDuplicate .py files found:")
        for hash_val, files in duplicates.items():
            print(f"\nHash: {hash_val}")
            for file in files:
                print(f"  {file}")
    else:
        print("\nNo duplicate .py files found.")